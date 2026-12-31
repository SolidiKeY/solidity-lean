import Solidity.DecreasesSpec.Translate
import Solidity.Calculus.RewritePast.Apply
import Solidity.Calculus.TotalRecursion.Frames

/-!
# The group of a `decreases` declaration

`decreases_group F := P D ["f" ↦ i, "g" ↦ j]` defines the `RecGroup` `F` of
the contract of the program `P` (a definition by `sol{ … }` that calls into the
group), one recursive group of the declaration `D`: the `requires` and
`ensures` of its functions (`recSpecContract`), the measures `translate` gives
them, and their frames (`rec_frame%`), read off `P`'s calls. It refuses a frame
that writes a parameter binding read by its postcondition. It is a command
because the frames are.  Nothing trusts it: the kernel checks `F.reads`, that
every other field is what the functions of this directory compute (`Reads`),
and for each function `f` that `P` calls from outside the group `F.source_f`,
that the body of `P`'s first such call is the group's unrolling.  Another call
may have other fresh names in its body, and has no such theorem.
-/

namespace Solidity.DecreasesSpec

open Solidity.TotalRecursion
open LoopMetrics (NatTuple)
open Lean Meta Elab

/-- The bound of a group's tuples: in each component the largest of the
functions' (a word's, where one gives none), below which `RecGroup.Defined`
asks every function's measure to be. -/
def groupBound (tuples : List (List Component)) : (n : Nat) → NatTuple n
  | 0 => ()
  | n + 1 => ((tuples.map fun cs => (cs.head?.bind (·.bound)).getD (2 ^ 256)).foldl max 0,
    groupBound (tuples.map List.tail) n)

/-- The clauses' tuples of the functions `fs`. -/
def tuplesOf (D : List Clause) (fs : List String) : List (List Component) :=
  fs.filterMap fun f => (D.find? (·.fn == f)).map (·.tuple)

variable {C : Contract} {D : List Clause} {ι : Type} {n : Nat} {F : RecGroup C ι n}
  {name : ι → String}

/-- **`F` is the group `D` declares**, `i` the function `name i`: its functions
are a whole recursive group, each with its source contract and its translated
measure.  Of the bodies it says nothing: `F.source_f` does, for `P`'s first call of `f`. -/
structure Reads (C : Contract) (D : List Clause) (F : RecGroup C ι n) (name : ι → String) :
    Prop where
  group : ∀ i, group (graph C).calls (name i) = F.funs.map name
  bound : F.bound = groupBound (tuplesOf D (F.funs.map name)) n
  measure : ∀ i, (translate C D (name i)).map Measure.tuple = .ok ⟨F.ps i, n, F.measure i⟩
  contract : ∀ i, recSpecContract C (name i) = .ok ⟨F.ps i, F.rs i, F.requires i, F.ensures i⟩

/-- **The group's measure is the source's clause**: at a function's entry, the
values of the clause's components there. -/
theorem Reads.entry (h : Reads C D F name) (i : ι) :
    ∃ M, translate C D (name i) = .ok M ∧ ∃ (hp : F.ps i = M.ctx.toNCtx.ctx)
      (hn : M.clause.tuple.length = n), ∀ σ : State C (F.ps i),
      (LoopMetrics.eval σ (F.measure i)).toOption =
        hn ▸ entryValues M.decl M.ctx (hp ▸ σ) M.clause.tuple := by
  have hm := h.measure i
  cases ht : translate C D (name i) with
  | error => rw [ht] at hm; cases hm
  | ok M =>
    rw [ht] at hm
    refine ⟨M, rfl, ?_⟩
    have hm := Except.ok.inj hm
    unfold Measure.tuple at hm
    generalize F.measure i = m at hm ⊢
    generalize F.ps i = ps at m hm ⊢
    cases hm
    exact ⟨rfl, rfl, (translate_eval ht).2.2.2.2⟩

/-- **The call theorem of a declaration**: with the obligation `Measured`, a
call of `name i` with the group's body (a source call's where `F.source_f` says
so; `Reads` ties `F` to `D`, and the proof does not use it) whose arguments meet its `requires` returns with its `ensures`: it is not exhausted,
nor does it revert, panic or diverge.  The premise `weight … < D` is the
caller's to show: fewer tuples below the measure, within the group's bound, than
the `D` frames the call is unrolled to (`recDepth`, 1024, in a source program).
**Without a bound that gives it, nothing is claimed about a deep call**: it may
be exhausted, which the diamond alone accepts. -/
theorem Reads.call [DecidableEq ι] (_ : Reads C D F name) {μ : ι → Mutability}
    (hF : F.Measured μ) (i : ι) (D : Nat) {Γ Γ' : Ctx} {args : Args C Γ (F.ps i)}
    (ret : CallRet Γ (F.rs i) Γ') {σ : State C Γ} {a : TEnv C σ.H (F.ps i)}
    (ha : args.evalT σ = .ok a) (hr : holds (σ.withEnv a) (F.requires i))
    (hw : weight F.bound (F.rank i (σ.withEnv a)) < D) :
    F.Returns i (F.callBody D i ()) (σ.withEnv a) ∧
    ∃ o, Stmt.run σ (.callRec (name i) D args ret (F.callBody D i)) = .ok o := by
  obtain ⟨_, _, _, h⟩ :=
    (recursive_decreases _ _ _ F).1 (.inr ⟨_, hF⟩) i D _ _ (name i) args ret σ a ha hr hw
  exact ⟨hF.returns i D _ hr hw, _, h⟩

/-! ## Evaluation in the kernel

The kernel does not unfold recursion on a measure: its equations are rewritten. -/

/-- `normal% t`: `t`, reduced. -/
elab "normal% " t:term : term => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  reduce (← instantiateMVars e)

/-- `graph C = …`, by the equations of the call graph. -/
macro "decreases_graph " C:ident : tactic => `(tactic|
  (have hf : Contract.funs $C = normal% (Contract.funs $C) := rfl
   have hv : Contract.vars $C = normal% (Contract.vars $C) := rfl
   unfold graph calls unreadableCall
   simp only [hf, hv, List.map, List.filterMap, FunDecl.callees, RawStmt.calleesList,
     RawStmt.flatMapDeep, RawStmt.exprs, RawExpr.callees, callValueName, RawStmt.declsList,
     RawStmt.decls, RawStmt.declared?, RawStmt.binds, RawLoopSpec.exprs,
     List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
     List.nil_append, List.cons_append, Option.toList_some, Option.toList_none]
   rfl))

/-- `recSpecContract C "f" = …`, by the equations of the specification compiler. -/
macro "decreases_contract " C:ident f:str : tactic => `(tactic|
  (have hd : Semantics.lookupBy $f (Contract.funs $C) =
     normal% (Semantics.lookupBy $f (Contract.funs $C)) := rfl
   unfold recSpecContract
   simp only [hd, FunDecl.paramCtx, List.mapM_cons, List.mapM_nil, SpecExpr.fml, SpecExpr.fml.cond,
     SpecExpr.fml.iff, SpecExpr.memPath,
     SpecExpr.term, SpecExpr.termPair, SpecExpr.read, SpecExpr.path, SpecExpr.isNum]
   rfl))

/-- `(translate C D "f").map Measure.tuple = …`, from `hg : graph C = …`. -/
macro "decreases_measure " C:ident D:ident f:str hg:ident : tactic => `(tactic|
  (have hv : List.findSome? (violation (graph $C) $D) $D = none := by rw [$hg:ident]; decide +kernel
   have hd : Semantics.lookupBy $f (Contract.funs $C) =
     normal% (Semantics.lookupBy $f (Contract.funs $C)) := rfl
   have hc : List.find? (fun c => c.fn == $f) $D =
     normal% (List.find? (fun c => c.fn == $f) $D) := rfl
   simp only [translate, hv, hd, hc, components, component, SpecExpr.usesOld, SpecExpr.any,
     SpecExpr.foldMap, SpecExpr.names, entryTerm, SpecExpr.term, SpecExpr.termPair, SpecExpr.read,
     SpecExpr.memPath,
     SpecExpr.path, SpecExpr.isNum, FunDecl.paramCtx]
   rfl))

/-! ## The command -/

/-- What `decreases_group` writes of the function `f` of the group `fs`, quoted
at the contract `c`, as the arguments of one application: `ps`, `rs`,
`requires`, `ensures`, `measure`, and the group's bound. -/
def quoteMember [FreshNames] (C : Contract) (c : Expr) (D : List Clause) (fs : List String)
    (f : String) : TermElabM Expr := do
  let M ← ofExcept (translate C D f)
  let ⟨ps, rs, req, ens⟩ ← ofExcept (recSpecContract C f)
  let whole := group (graph C).calls f
  unless whole == fs do throwError "decreases_group: the recursive group of {f} is {whole}"
  let rec bounds : {n : Nat} → NatTuple n → List Expr
    | 0, _ => [] | _ + 1, b => mkRawNatLit b.1 :: bounds b.2
  return mkAppN (mkConst ``Reads) <| #[toExpr ps, toExpr rs, Fml.quote c req,
    Fml.quote c ens, M.metrics.quote c (toExpr M.ctx.toNCtx.ctx)] ++
    bounds (groupBound (tuplesOf D fs) M.clause.tuple.length)

-- Drop one frame slot without changing the order of the other slots.
private def dropSlot (slot : Nat) (Γ : Ctx) : Option ((Δ : Ctx) × Thin Δ Γ) :=
  match slot, Γ with
  | _, [] => none
  | 0, _ :: Γ => some ⟨Γ, .drop .refl⟩
  | n + 1, t :: Γ => (dropSlot n Γ).map fun ⟨Δ, h⟩ => ⟨t :: Δ, .keep h⟩

/-- A parameter binding written by the frame and read by its source postcondition.
The source formula is first-order, so thinning tests dependence under its binders.
The body analysis counts writes to caller slots, including destinations of calls. -/
def writtenPostParam (F : RecGroup C ι n) (i : ι) (f : String) : Option String := do
  let d ← Semantics.lookupBy f C.funs
  let params := d.params.reverse
  let frame := F.body i (fun _ => 0) (fun _ _ => Prog.recBase)
  (frame.writesAt 0).findSome? fun (_, slot) => do
    if slot < (F.rs i).length then none else
    let j := slot - (F.rs i).length
    let ⟨_, h⟩ ← dropSlot j (F.ps i)
    let thinning := Thin.keepAll (F.rs i) (Thin.keepAll Olds h)
    if ((F.ensures i).thinFO? thinning).isNone then params[j]?.map Prod.fst else none

/-- `decreases_group F := P D ["f" ↦ i, …]`: see the module's docstring.  The
functions are in declaration order, and their indices are patterns that cover
the index type (`()`, or the constructors of an enumeration, by their full names). -/
syntax (name := decreasesGroup) (docComment)? "decreases_group " ident " := " ident ppSpace ident
  " [" (str " ↦ " term),* "]" : command

open Command in
@[command_elab decreasesGroup] def elabDecreasesGroup : CommandElab := fun stx => do
  let `($[$doc?:docComment]? decreases_group $F := $P $D [$[$gs ↦ $is],*]) := stx
    | throwUnsupportedSyntax
  let gs : Array (TSyntax `str) := gs.map (⟨·.raw⟩)
  let fs := gs.toList.map (·.getString)
  let P' ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo P
  let D' ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo D
  let info ← getConstInfo P'
  let some c := if info.type.isAppOf ``Prog then (info.type.getArg! 0).constName? else none
    | throwErrorAt P "decreases_group: {P'} is no program of a named contract"
  if fs.isEmpty then throwErrorAt F "decreases_group: a group has a function"
  let members ← liftTermElabM <| Term.withoutErrToSorry <| gs.mapM fun g => do
    let member ← `(quoteMember $(mkCIdent c) (mkConst $(quote c)) $(mkCIdent D') $(quote fs) $g)
    return (← Term.elabTerm (← `(by_elab $member:term)) none).getAppArgs
  let bound := members[0]!.toList.drop 5 |>.filterMap (·.rawNatLit?)
  let cases (ts : Array Term) : TermElabM Term := `(fun $[| $is => $ts]*)
  -- a field all functions share is constant, so that it reduces at any index
  let family (ts : Array Term) (same : Bool) : TermElabM Term :=
    if same then `(fun _ => $(ts[0]!)) else cases ts
  let define (name : Lean.Name) (thm : Bool) (type : Expr) (value : TermElabM Expr) : TermElabM Unit :=
    Term.withDeclName name do
      let type ← instantiateMVars type
      let value ← value
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars value
      let hints := .regular (getMaxHeight (← getEnv) value + 1)
      if thm then addDecl <| .thmDecl { name, levelParams := [], type, value }
      else addAndCompile <| .defnDecl { name, levelParams := [], type, value, hints, safety := .safe }
      addDeclarationRangesFromSyntax name stx F
  let F' := (← getCurrNamespace) ++ F.getId
  liftTermElabM <| Term.withoutErrToSorry do
    let ι ← inferType (← Term.withSynthesize <| Term.elabTerm is[0]! none)
    let type := mkApp3 (mkConst ``RecGroup) (mkConst c) ι (toExpr bound.length)
    define F' false type do
      let quoted (k : Nat) : TermElabM Term := do
        let es := members.map (·[k]!)
        family (← es.mapM Term.exprToSyntax) (es.all (· == es[0]!))
      let bodies ← family (← gs.mapM fun g => `(rec_frame% $P $g:str [$[$gs:str ↦ $is],*]))
        (fs.length == 1)
      let bound ← bound.foldrM (fun b (t : Term) => `(($(quote b), $t))) (← `(()))
      let candidate ← Term.elabTermEnsuringType (← `({
        ps := $(← quoted 0), rs := $(← quoted 1), body := $bodies, requires := $(← quoted 2)
        ensures := $(← quoted 3), measure := $(← quoted 4), bound := $bound, funs := [$is,*]
        complete := fun i => by cases i <;> simp })) type
      Term.synthesizeSyntheticMVarsNoPostponing
      let candidate ← instantiateMVars candidate
      for (f, pattern) in fs.toArray.zip is do
        let i ← Term.elabTermEnsuringType pattern ι
        let finding ← mkAppM ``writtenPostParam #[candidate, ← instantiateMVars i, toExpr f]
        let result ← withTransparency .all <| whnf finding
        unless result.isAppOfArity ``Option.none 1 do
          unless result.isAppOfArity ``Option.some 2 do
            throwErrorAt F "decreases_group: could not check the parameter writes of {f}"
          let parameter ← withTransparency .all <| whnf (result.getArg! 1)
          throwErrorAt F "decreases_group: {f} writes parameter {parameter}, which its postcondition reads"
      pure candidate
    if let some doc := doc? then addDocStringCore F' (← getDocStringText doc)
    for (f, i) in fs.toArray.zip is do
      -- a call from inside the group has a frame below, a bound variable
      let some s := info.value!.find? fun s => Frames.callee? s == some f &&
        !(s.getArg! 9).hasLooseBVars | continue
      let lhs ← Term.withSynthesize <| Term.elabTerm
        (← `(RecGroup.callBody $(mkCIdent F') recDepth $i)) none
      define (F' ++ Lean.Name.mkSimple s!"source_{f}") true (← mkEq lhs (s.getArg! 9)) (mkEqRefl lhs)
  let id (s : String) := mkIdentFrom F (F.getId ++ Lean.Name.mkSimple s)
  let (C, g, name) := (mkCIdent c, id "graph", ← liftTermElabM <| cases (gs.map (⟨·.raw⟩)))
  let proofs (tac : TSyntax `str → CommandElabM (TSyntax `tactic)) : CommandElabM Term := do
    let ts ← gs.mapM fun g => do `(by $(← tac g):tactic)
    liftTermElabM <| cases ts
  elabCommand <| ← `(theorem $g : graph $C =
      ⟨by_elab return toExpr (graph $C).calls, by_elab return toExpr (graph $C).unreadable⟩ := by
    decreases_graph $C)
  elabCommand <| ← `(theorem $(id "reads") : Reads $C $D $F $name where
    group := $(← proofs fun _ => `(tactic| (rw [$g:ident]; decide +kernel)))
    bound := rfl
    measure := $(← proofs fun f => `(tactic| (
      show Except.map Measure.tuple (translate $C $D $f) = _
      decreases_measure $C $D $f $g)))
    contract := $(← proofs fun f => `(tactic| (
      show recSpecContract $C $f = _
      decreases_contract $C $f))))

end Solidity.DecreasesSpec
