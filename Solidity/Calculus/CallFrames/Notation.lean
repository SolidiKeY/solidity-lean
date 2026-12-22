import Solidity.Calculus.CallFrames.Keep
import Solidity.Calculus.PrintStmt
import Solidity.Calculus.Recursion

/-!
# Writing a location set: `locs![address to, uint v | balances[to], total]`

`locs![T x, … | l, …]` reads the locations of an `assignable` or a `reads`
clause (`spec_locs`, `SpecSyntax.lean`) as a typed `LocSet` at the locals
listed, outermost first, as `cdlIn` lists a contract's
(`Calculus/FunContract.lean`).  A location is checked where it is read: its
root and members against the contract, its keys against their types.  A key is
a local, a literal, `true`, `false`, `msg.sender`, `msg.value`,
`block.timestamp` or `address(this)`; any other key is refused, and
`balances[*]` names every entry.

`core_contract_frame A keep qs req ens` proves the call at the head of the
goal by its callee's contract and frame (`useContractFrame_of_valid`), the
facts at the caller's locations `qs` kept (`keep`).  The callee is checked
against `A` by `rfl`: one that may write elsewhere is refused.
`core_contract_frame_walk` leaves "pre" and "post" as sequents.

`core_contract_split` splits the conjunction an `if` or a `require` leaves.

`callee% φ` is the body `φ`'s call runs, for `assigns` and `reads`;
`LocSet.str` prints a location set over named locals.
-/

namespace Solidity.CallFrames

open Lean Elab Term Meta Tactic

/-! ## Reading -/

/-- The position `n` as an index term. -/
private def idxStx : Nat → TermElabM Lean.Term
  | 0 => `(Idx.here)
  | n + 1 => do `(Idx.there $(← idxStx n))

/-- A key of a location: a local of `ns` (innermost first), a literal or a
value of the environment. -/
private partial def keyStx (ns : List String) (e : TSyntax `spec_expr) : TermElabM Lean.Term := do
  match e with
  | `(spec_expr| ( $a )) => keyStx ns a
  | `(spec_expr| address ( $a )) => keyStx ns a
  | `(spec_expr| $n:num) => `(Simple.lit $n rfl)
  | `(spec_expr| $x:ident) =>
    match x.getId.toString false with
    | "true" => `(Simple.bool true)
    | "false" => `(Simple.bool false)
    | "msg.sender" => `(Simple.env .msgSender rfl)
    | "msg.value" => `(Simple.env .msgValue rfl)
    | "block.timestamp" => `(Simple.env .timestamp rfl)
    | "this" => `(Simple.env .selfAddress rfl)
    | s => match ns.findIdx? (· == s) with
      | some i => `(Simple.local $(← idxStx i))
      | none => throwErrorAt x "a key is a local, a literal or a value of the environment, not {s}"
  | _ => throwErrorAt e "a key is a local, a literal or a value of the environment; \
      `[*]` names every entry"

/-- The type a location elaborated to. -/
private def locTy (l : Expr) : TermElabM Expr := do
  let ty ← whnf (← instantiateMVars (← inferType l))
  let_expr LocPat _ _ T := ty | throwError "not a location{indentExpr ty}"
  whnf T

/-- A location at the contract `c` and the locals `Γ`, named `ns`. -/
private partial def elabLoc (c Γ : Expr) (ns : List String) (l : TSyntax `spec_loc) :
    TermElabM Expr := do
  let cS ← exprToSyntax c
  let ΓS ← exprToSyntax Γ
  let done (msg : MessageData) (e : Lean.Term) : TermElabM Expr := withRef l do
    try
      let e ← withSynthesize <| elabTerm e none
      let e ← instantiateMVars e
      if e.hasExprMVar then throwError msg
      pure e
    catch _ => throwErrorAt l msg
  let member (b : Expr) (f : String) : TermElabM Expr := do
    let e ← `(LocPat.field (C := $cS) (Γ := $ΓS) $(← exprToSyntax b) $(quote f) rfl)
    done m!"no member {f} here" e
  let entry (b : Expr) (i? : Option Lean.Term) : TermElabM Expr := do
    let T ← locTy b
    let some it ← (do
      let_expr Ty.ref R := T | pure none
      let R ← whnf R
      if R.isAppOf ``RefTy.mapping then return some (← `(IndexTy.map))
      if R.isAppOf ``RefTy.array then return some (← `(IndexTy.arr .dyn))
      if R.isAppOf ``RefTy.fixed then return some (← `(IndexTy.arr .fixed))
      pure none : TermElabM (Option Lean.Term))
      | throwErrorAt l "indexing something that is not a mapping or an array"
    let bS ← exprToSyntax b
    match i? with
    | some i => do
        let e ← `(LocPat.index (C := $cS) (Γ := $ΓS) $it $bS $i)
        done m!"a key of another type is expected here" e
    | none => do
        let e ← `(LocPat.all (C := $cS) (Γ := $ΓS) $it $bS)
        done m!"no entries here" e
  match l with
  | `(spec_loc| $x:ident) =>
    let n :: fs := x.getId.components.map (·.toString false) | throwUnsupportedSyntax
    let b ← match ns.findIdx? (· == n) with
      | some i => do
        let e ← `(LocPat.alias (C := $cS) (Γ := $ΓS) $(← idxStx i))
        done m!"{n} is not a storage local" e
      | none => do
        let e ← `(LocPat.root (C := $cS) (Γ := $ΓS) $(quote n) rfl)
        done m!"unknown state variable {n}" e
    fs.foldlM member b
  | `(spec_loc| $a:spec_loc.$f:ident) => member (← elabLoc c Γ ns a) (f.getId.toString false)
  | `(spec_loc| $a:spec_loc [ * ]) => entry (← elabLoc c Γ ns a) none
  | `(spec_loc| $a:spec_loc [ $e:spec_expr ]) =>
    entry (← elabLoc c Γ ns a) (some (← keyStx ns e))
  | _ => throwUnsupportedSyntax

/-- The locations of a clause, as a `LocSet C Γ`. -/
def elabLocs (c Γ : Expr) (ns : List String) (ls : TSyntax `spec_locs) : TermElabM Expr := do
  let ty := mkApp2 (mkConst ``LocSet) c Γ
  let elems ← match ls with
    | `(spec_locs| \nothing) => pure #[]
    | `(spec_locs| $ls:spec_loc,*) => ls.getElems.mapM (elabLoc c Γ ns)
    | _ => throwUnsupportedSyntax
  let items ← elems.mapM fun e => do `(⟨_, $(← exprToSyntax e)⟩)
  instantiateMVars (← withSynthesize <| elabTermEnsuringType (← `([$items,*])) (some ty))

/-- `locs![address to, uint v | balances[to], total]`: a location set at the
locals listed, outermost first, of the file's contract. -/
syntax "locs![" cdl_local,* " | " spec_locs "]" : term

/-- A local's name and type. -/
private def localStx (l : TSyntax `cdl_local) : TermElabM (String × Lean.Term) := do
  let prim (t : Ident) : TermElabM Lean.Term := match t.getId.toString with
    | "uint" | "address" => `(PrimTy.uint)
    | "int" => `(PrimTy.int)
    | "bool" => `(PrimTy.bool)
    | s => throwErrorAt t "locs: a value local is a uint, int, address or bool, not {s}"
  match l with
  | `(cdl_local| $t:ident $x:ident) =>
    return (x.getId.toString, ← `(LTy.val $(← prim t)))
  | `(cdl_local| $t:ident[] storage $x:ident) =>
    return (x.getId.toString, ← `(LTy.alias (RefTy.array (Ty.prim $(← prim t)))))
  | _ => throwErrorAt l "locs: a value local or a storage array"

elab_rules : term
  | `(locs![ $ls,* | $ss ]) => do
    let c ← instantiateMVars (← elabTermAndSynthesize (← `(InContract.contract)) (mkConst ``Contract))
    let c ← withTransparency .instances <| whnf c
    let ps ← ls.getElems.toList.mapM localStx
    let ps := ps.reverse
    let Γ ← elabTermEnsuringType (← `([$(ps.toArray.map (·.2)),*])) (some (mkConst ``Ctx))
    elabLocs c (← instantiateMVars Γ) (ps.map (·.1)) ss

/-! ## Printing -/

/-- A key over the locals `ns`, innermost first. -/
def keyStr {C : Contract} {Γ : Ctx} (ns : List String) {p : PrimTy} : Simple C Γ p → String
  | .lit n _ => toString n
  | .bool b => toString b
  | .local i => ns.getD i.toNat s!"#{i.toNat}"
  | .env k _ => k.toStr

/-- A location as an `assignable` clause writes it. -/
def LocPat.str {C : Contract} {Γ : Ctx} (ns : List String) : {T : Ty} → LocPat C Γ T → String
  | _, .root r _ => r
  | _, .alias i => ns.getD i.toNat s!"#{i.toNat}"
  | _, .field b f _ => s!"{b.str ns}.{f}"
  | _, .index _ b i => s!"{b.str ns}[{keyStr ns i}]"
  | _, .all _ b => s!"{b.str ns}[*]"

/-- A location set as an `assignable` clause writes it, over the locals
`ns`, innermost first. -/
def LocSet.str {C : Contract} {Γ : Ctx} (ns : List String) (L : LocSet C Γ) : String :=
  if L.isEmpty then "\\nothing" else ", ".intercalate (L.map fun l => l.2.str ns)

/-! ## The tactic -/

/-- The names of the locals behind the context `H`, innermost first, as they
print. -/
private partial def hypNames (H : Expr) : MetaM (List Expr) := do
  let H ← whnfR (← instantiateMVars H)
  let a := H.getAppArgs
  match H.getAppFn.constName? with
  | some ``Hyps.all => return a[4]! :: (← hypNames a[3]!)
  | some ``Hyps.bind => return a[5]! :: (← hypNames a[3]!)
  | some ``Hyps.upd => return (← Delab.updShape (← hypNames a[4]!) a[6]!).2
  | some ``Hyps.pre | some ``Hyps.havoc | some ``Hyps.grow => hypNames a[3]!
  | _ => return []

/-- The context at the head of `φ`, its locals and the rest: `Contract.peel`,
after the context another rule left written (`H.wrap φ`). -/
private partial def peel (C φ : Expr) : MetaM (Expr × Expr × Expr) := do
  let φ ← whnfR (← instantiateMVars φ)
  let nil := ctxE []
  if φ.isAppOfArity ``Hyps.wrap 5 then
    let a := φ.getAppArgs
    Contract.peel C a[3]! a[2]! a[4]!
  else Contract.peel C (mkApp2 (mkConst ``Hyps.nil) C nil) nil φ

/-- The names of a call's parameters as they print, innermost first. -/
private partial def argNames (args : Expr) : MetaM (List Expr) := do
  let args ← whnfR (← instantiateMVars args)
  let a := args.getAppArgs
  if a.size < 7 then return []
  return a[5]! :: (← argNames a[3]!)

/-- Printed names as strings. -/
private def strs (ns : List Expr) : MetaM (List String) :=
  ns.mapM fun x => return ((← ppVar? x).map (·.getId.toString false)).getD ""

/-- A location set as `LocSet.str` prints it, or as a term. -/
private def showLocs (C Γ L : Expr) (ns : List String) : MetaM MessageData := do
  try
    let e ← mkAppOptM ``LocSet.str #[C, Γ, toExpr ns, L]
    return m!"{← unsafe evalExpr String (mkConst ``String) e}"
  catch _ => return m!"{L}"

/-- The call a formula starts with: the context before it, its locals, its
arguments, the locals of its results and its callee's body. -/
private def headCall (who : String) (C φ : Expr) :
    MetaM (Expr × Expr × Expr × Expr × Expr) := do
  let (H, Γ, χ) ← peel C φ
  let none' {α} : MetaM α := throwError "{who}: no call at the head of the formula"
  unless χ.isAppOf ``Fml.modal do none'
  let P ← whnfR χ.getAppArgs[5]!
  unless P.isAppOf ``Prog.cons do none'
  let s ← whnfR P.getAppArgs[4]!
  unless s.isAppOf ``Stmt.call do none'
  let arg (n : Lean.Name) : MetaM Expr := do
    let some x ← s.getAppArgs.findM? fun x => return (← whnfR (← inferType x)).isAppOf n
      | none'
    pure x
  let ret ← whnfR (← inferType (← arg ``CallRet))
  return (H, Γ, ← arg ``Args, ret.getAppArgs[1]!, ← arg ``Prog)

/-- `callee% φ`: the body of the function `φ`'s first statement calls, for
`assigns` and `reads`: `callee% dl!{ [ r = quote(a); ] true }`. -/
syntax "callee% " term:max : term

elab_rules : term
  | `(callee% $φ) => do
    let φ ← instantiateMVars (← withSynthesize <| elabTerm φ none)
    let_expr Fml C _ := (← whnfR (← inferType φ)) | throwError "callee%: not a formula"
    let (_, _, _, _, body) ← headCall "callee%" C φ
    return body

/-- `core_contract_frame` on `⊨ᶠ φ`: the call at the head of `φ`'s first box,
behind its context, proved by `rule`, the goals `hc`, `pre` and `post` left.
The caller's locations are read at the names of the goal's locals. -/
def run (rule : Lean.Name) (A : Lean.Term) (qs : TSyntax `spec_locs) (req ens : Lean.Term) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let_expr Fml.Valid C φ := ty | throwError "core_contract_frame: expected a goal `⊨ᶠ φ`, scoped"
  let (H, Γ, args, rs, body) ← headCall "core_contract_frame" C φ
  let ps := (← whnfR (← inferType args)).getAppArgs[2]!
  let ns ← strs (← hypNames H)
  let Q ← elabLocs C Γ ns qs
  let A ← Term.withSynthesize <| Term.elabTermEnsuringType A (some (mkApp2 (mkConst ``LocSet) C ps))
  let A ← instantiateMVars A
  -- the two checks first, for their own messages
  unless ← isDefEq (← mkAppOptM ``assigns #[C, ps, A, rs, none, body]) (mkConst ``Bool.true) do
    throwError "core_contract_frame: the callee may write outside its frame, \
      assignable {← showLocs C ps A (← strs (← argNames args))}"
  unless ← isDefEq (← mkAppM ``keeps #[A, args, Q]) (mkConst ``Bool.true) do
    throwErrorAt qs "core_contract_frame: a location the frame covers, or not a word or an array"
  let HS ← Term.exprToSyntax H
  let AS ← Term.exprToSyntax A
  let hF ← Term.exprToSyntax (← mkAppM ``keep_frame #[A, args, Q])
  let r := mkIdent rule
  let tac ← if rule == ``useContractFrame then
      `(tactic| refine $r (R := RuleSet.all) (H := $HS) (A := $AS) (req := ?req) (ens := ?ens)
        $hF ?hc ?pre ?post (by rfl) (by rfl) (by rfl) (by rfl))
    else
      `(tactic| refine $r (H := $HS) (A := $AS) (req := ?req) (ens := ?ens)
        $hF ?hc ?pre ?post (by rfl) (by rfl) (by rfl) (by rfl))
  evalTactic tac
  evalTactic (← `(tactic| case req => exact $req))
  evalTactic (← `(tactic| case ens => exact $ens))

/-- `core_contract_frame A keep qs req ens`: a call by its callee's contract
and frame `A` (`useContractFrame_of_valid`), the caller's locations `qs`
kept; its goals `hc`, `pre` and `post` left as `⊨ᶠ`. -/
syntax "core_contract_frame " term:max " keep " "(" spec_locs ")" ppSpace term:max ppSpace
  term:max : tactic

/-- `core_contract_frame_walk`: the same, `pre` and `post` left as sequents
(`useContractFrame`), for a walk. -/
syntax "core_contract_frame_walk " term:max " keep " "(" spec_locs ")" ppSpace term:max ppSpace
  term:max : tactic

/-- `core_contract_split`: the two goals of a conjunction behind its context
(`andRight` on `⊨ᶠ φ`), so that a call in a branch of an `if` or a `require`
is at the head of a goal. -/
elab "core_contract_split" : tactic => withMainContext do
  let ty ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  let_expr Fml.Valid C φ := ty | throwError "core_contract_split: expected a goal `⊨ᶠ φ`, scoped"
  let (H, _, χ) ← peel C φ
  unless χ.isAppOf ``Fml.and do
    throwError "core_contract_split: no conjunction at the head of the formula"
  let H ← Term.exprToSyntax H
  evalTactic (← `(tactic| refine $(mkIdent ``Solidity.valid_wrap_and) (H := $H) ?_ ?_))

elab_rules : tactic
  | `(tactic| core_contract_frame $A keep ($qs) $req $ens) =>
    run ``useContractFrame_of_valid A qs req ens
  | `(tactic| core_contract_frame_walk $A keep ($qs) $req $ens) =>
    run ``useContractFrame A qs req ens

end Solidity.CallFrames
