import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Recursion
import Solidity.Calculus.Sum.Update
import Solidity.Calculus.SurfaceSpec

/-!
# A box proved clause by clause

`sol_auto` proves a specification's clauses as one goal within one declaration's heartbeats, and
the marketplace's are too many. `clauses_theorem` runs it once for every few clauses and joins the
proofs (`valid_box_and`); the theorem it adds is the whole obligation. Three clauses the closer
misses are proved from others it closes:

* the frame `¬(a ∧ b) → r` of a nested mapping entry from `¬a → r` and `¬b → r`;
* `x > e` from `¬(x ≤ e)` (`gt_of_not_le`);
* `¬(x = 2^256 - 1) → a = x + 1` from the wrapping `a = x +% 1` (`add_of_addW`).

`unbooked` proves a `payable` function's obligation from the one whose entry books no payment: the
closer's cost grows about twentyfold with the two updates of the booking.
-/

namespace Solidity.Examples.Stress.NftMarketplace
open MappingSum
variable {C : Contract} {Γ Γ₁ Γ₀ : Ctx}

/-- Two postconditions of a box give a third that follows from both. -/
theorem valid_box_and (H : Hyps C [] Γ) {P : Prog C Γ Γ₁}
    {κ : Frames C Γ₁ Γ₀} {φ ψ χ : Fml C Γ₀} (h : ∀ τ, holds τ φ → holds τ ψ → holds τ χ)
    (h₁ : Fml.Valid (H.wrap (.modal .box P κ φ))) (h₂ : Fml.Valid (H.wrap (.modal .box P κ ψ))) :
    Fml.Valid (H.wrap (.modal .box P κ χ)) := fun σ =>
  H.wrap_and (fun τ a b => by
    rw [holds_modal_iff] at a b ⊢; revert a b
    cases (Prog.runSt τ P).bind (Frames.runSt · κ) with
    | ok s => exact fun a b => ⟨h _ a.1 b.1, a.2⟩
    | error e => exact fun a _ => ⟨trivial, a.2⟩) σ (h₁ σ) (h₂ σ)
theorem gt_of_not_le (τ : State C Γ) {i : Idx Γ (.val .uint)} {k : EnvKey} {h₁ h₂}
    (h : holds τ (.not (.eq (.app2 (.binop .le h₁) (.pvV i) (.app0 (.env k)))
      (.app0 (.lit (p := .bool) (true : Bool)))))) :
    holds τ (.eq (.app2 (.binop .gt h₂) (.pvV i) (.app0 (.env k)))
      (.app0 (.lit (p := .bool) (true : Bool)))) := by
  change ¬ some (decide ((TEnv.get i τ.env : Word).val ≤ (τ.envVal k).val)) = some true at h
  change some (decide ((TEnv.get i τ.env : Word).val > (τ.envVal k).val)) = some true
  simp only [Option.some.injEq, decide_eq_true_eq] at h ⊢; omega
/-- `2^256 - 1`, a literal. -/ abbrev uintMax : Int :=
  115792089237316195423570985008687907853269984665640564039457584007913129639935
theorem add_of_addW (τ : State C Γ) {i : Idx Γ (.val .uint)} {a : Tm C Γ (.val .uint)}
    {m one : Word} {h₁ h₂} (hm : m.val = uintMax) (h1 : one.val = 1)
    (h : holds τ (.eq a (.app2 (.binop .addW h₁) (.pvV i) (.app0 (.lit one))))) :
    holds τ (.imp (.not (.eq (.pvV i) (.app0 (.lit m))))
      (.eq a (.app2 (.binop .add h₂) (.pvV i) (.app0 (.lit one))))) := by
  intro h'; refine Eq.trans h ?_
  change ¬ some (TEnv.get i τ.env : Word) = some m at h'
  change (some (TEnv.get i τ.env : Word)).bind (binopT .addW h₁ · (some one)) =
    (some (TEnv.get i τ.env : Word)).bind (binopT .add h₂ · (some one))
  generalize (TEnv.get i τ.env : Word) = x at h' ⊢
  have hx := word_bounds x; unfold Semantics.uintBound at hx
  have hne : x.val ≠ uintMax := fun h => h' (congrArg some (Subtype.ext (h.trans hm.symm)))
  simp only [binopT, BinOp.shortT, BinOp.evalT, BinOp.evalNum, BinOp.arithInt, Option.bind_some, h1]
  unfold uintMax at hne
  rw [Int.emod_eq_of_lt (by omega) (by unfold Semantics.uintBound; omega)]
/-- What holds after `{ old := storage }` from every ledger and balance holds after
`{ old := storage ‖ net := … ‖ selfBalance := … }`. -/
theorem unbooked {σ : State C Γ} {x : Var} {a v w : Tm C Γ (.val .uint)} {φ : Fml C (.old :: Γ)}
    (h : ∀ nt sb, holds { σ with net := nt, selfBalance := sb }
      (.upd .box (.decl .nil x (.store (.app0 .storage))) φ)) :
    holds σ (.upd .box (.snoc (.snoc (.decl .nil x (.store (.app0 .storage))) (.net a .add v))
      (.selfBalance .add w)) φ) := by
  show Upd.afterT _ _ _ _
  unfold Upd.afterT; split
  · exact .inl trivial
  · rename_i g hg; intro σ' hl
    obtain ⟨g₁, h₁, hg⟩ := Option.bind_eq_some_iff.1 hg
    obtain ⟨g₀, h₀, h₁⟩ := Option.bind_eq_some_iff.1 h₁; cases h₀
    obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.1 h₁
    obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.1 h₁; cases h₁
    obtain ⟨_, _, hg⟩ := Option.bind_eq_some_iff.1 hg
    obtain ⟨_, _, hg⟩ := Option.bind_eq_some_iff.1 hg; cases hg
    refine Upd.afterT.of_lands (h _ _) (g := State.globG _) ⟨rfl, hl.2.1, fun i => ?_⟩
    have := hl.2.2 i; cases i <;> exact this

open Lean Elab Command Term Meta

/-- `φ` with its entry `{ old := storage ‖ net := … ‖ selfBalance := … }` cut to
`{ old := storage }`. -/
elab "unbooked% " φ:term : term <= ty => do
  let e ← elabTermEnsuringType φ ty; synthesizeSyntheticMVarsNoPostponing
  let rec cut (e : Expr) : MetaM Expr := do
    let e ← whnfR e; let a := e.getAppArgs
    if e.isAppOfArity ``Fml.upd 6 then
      let V ← whnfR a[4]!; let U ← whnfR (V.getArg! 3)
      unless V.isAppOf ``Upd.snoc && U.isAppOf ``Upd.snoc do throwError "no payment booked"
      return mkAppN e.getAppFn (a.set! 4 (U.getArg! 3))
    if e.isAppOf ``Fml.imp || e.isAppOf ``Fml.bind then return e.appFn!.app (← cut e.appArg!)
    throwError "no entry:{indentExpr e}"
  cut (← whnfD (← instantiateMVars e))

/-- The conjuncts of `ψ`. -/
partial def atoms (ψ : Expr) : MetaM (List Expr) := do
  let ψ ← whnfR ψ
  unless ψ.isAppOfArity ``Fml.and 4 do return [ψ]
  return (← atoms (ψ.getArg! 2)) ++ (← atoms (ψ.getArg! 3))
/-- If `ψ` is a clause the closer misses: two clauses it closes, and `ψ` from their proofs. -/
partial def easier? (ψ : Expr) : TermElabM (Option (Expr × Expr × (Term → Term → MetaM Term))) := do
  let a := ψ.getAppArgs
  let has (e : Expr) (c : Lean.Name) := (e.find? (·.isConstOf c)).isSome
  let repl (b c : Lean.Name) (e : Expr) :=
    e.replace fun x => if x.isConstOf b then some (Lean.mkConst c) else none
  if ψ.isAppOfArity ``Fml.eq 5 && has ψ ``BinOp.gt && has ψ ``EnvKey.timestamp then
    let φ := mkApp3 (mkConst ``Fml.not) a[0]! a[1]! (repl ``BinOp.gt ``BinOp.le ψ)
    return some (φ, φ, fun h _ => `(gt_of_not_le _ (h₁ := rfl) (h₂ := rfl) $h))
  if ψ.isAppOf ``Fml.all then
    let some (l, r, _) ← easier? (← whnfR ψ.appArg!) | return none
    return some (ψ.appFn!.app l, ψ.appFn!.app r, fun h₁ h₂ => `(fun j k n =>
      (Classical.em _).elim (fun a => $h₂ j k fun b => n ⟨a, b⟩) ($h₁ j k)))
  unless ψ.isAppOfArity ``Fml.imp 4 do return none
  let n ← whnfR a[2]!
  unless n.isAppOfArity ``Fml.not 3 do return none
  let c ← whnfR (n.getArg! 2)
  if c.isAppOf ``Fml.eq && has a[3]! ``BinOp.add && !has c ``Op2.find then
    let φ := repl ``BinOp.add ``BinOp.addW a[3]!
    return some (φ, φ, fun h _ => `(add_of_addW _ (h₁ := rfl) (h₂ := rfl) rfl rfl $h))
  unless c.isAppOfArity ``Fml.and 4 do return none
  let side (i : Nat) := mkAppN ψ.getAppFn (a.set! 2 (n.appFn!.app (c.getArg! i)))
  return some (side 2, side 3, fun h _ => pure h)

/-- The box of `t`: its arguments, its clauses, and `t` with another postcondition. -/
def openBox (t : Expr) : TermElabM (Array Expr × List Expr × (Expr → Expr)) := do
  let (χ, wrap) ← Recursion.splitPrefix (← whnfD t)
  let χ ← whnfR χ
  unless χ.isAppOfArity ``Fml.modal 8 do throwError "no box:{indentExpr χ}"
  let a := χ.getAppArgs
  return (a, ← atoms a[7]!, fun ψ => wrap (mkAppN χ.getAppFn (a.set! 7 ψ)))
/-- The conjunction of `l`. -/
def conjAll (C Γ : Expr) (l : List Expr) : Expr :=
  l.dropLast.foldr (mkApp4 (mkConst ``Fml.and) C Γ) l.getLast!
/-- `clauses% i j φ`: the box `φ` with only the clauses `i` to `j` (from 0) of its postcondition. -/
elab "clauses% " i:num j:num φ:term:max : term <= ty => do
  let e ← elabTermEnsuringType φ ty; synthesizeSyntheticMVarsNoPostponing
  let (a, cs, boxed) ← openBox (← instantiateMVars e)
  return boxed (conjAll a[0]! a[3]! ((cs.drop i.getNat).take (j.getNat + 1 - i.getNat)))

/-- `clauses_theorem n k : φ`: the box `φ` is valid, `sol_auto` run once for every `k` clauses. -/
elab "clauses_theorem " n:ident k:num " : " φ:term : command => liftTermElabM do
  let t ← elabTerm φ none; synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars t
  let (a, clauses, boxed) ← openBox e
  let post := a[7]!; let all := conjAll a[0]! a[3]!
  let valid (e : Expr) := mkApp2 (mkConst ``Fml.Valid) a[0]! e
  let name := (← getCurrNamespace) ++ n.getId
  let add (n : Lean.Name) (type value : Expr) : TermElabM Expr := do
    addDecl (.thmDecl { name := n, levelParams := [], type, value := ← instantiateMVars value })
    return mkConst n
  -- the clauses to run, those the closer misses replaced; an arithmetic one runs alone
  let mut run := []; let mut alone := []
  for ψ in clauses do
    match ← withCurrHeartbeats (easier? ψ) with
    | some (l, r, _) => if l == r then alone := l :: alone else run := run ++ [l, r]
    | none => run := run ++ [ψ]
  let groups := alone ++
    (List.range ((run.length + k.getNat - 1) / k.getNat)).map fun i =>
      all ((run.drop (i * k.getNat)).take k.getNat)
  let proved ← groups.zipIdx.mapM fun (ψ, i) => withCurrHeartbeats do
    let g ← mkFreshExprSyntheticOpaqueMVar (valid (boxed ψ))
    let left ← Term.withoutErrToSorry do Tactic.run g.mvarId! <| Tactic.withoutRecover do
      Tactic.evalTactic (← `(tactic| sol_auto))
    unless left.isEmpty do throwError "open: {left}"
    return (ψ, ← add (name ++ .mkSimple s!"part{i}") (valid (boxed ψ)) g)
  withCurrHeartbeats do
  let goal ← mkFreshExprSyntheticOpaqueMVar (valid (boxed post))
  let some (_, H, _) ← Recursion.goalParts goal.mvarId! | throwError "no goal"
  let join (ψ : Expr) (p q : Expr × Expr) (t : Term) : TermElabM Expr := do
    let dom ← withLocalDeclD `τ (mkApp2 (mkConst ``State) a[0]! a[3]!) fun τ => do
      let holdsAt (φ : Expr) := mkApp4 (mkConst ``holds) a[0]! a[3]! τ φ
      mkForallFVars #[τ] (← mkArrow (holdsAt p.1) (← mkArrow (holdsAt q.1) (holdsAt ψ)))
    let h ← Term.withoutErrToSorry (elabTermEnsuringType t dom)
    synthesizeSyntheticMVarsNoPostponing
    return mkAppN (mkConst ``valid_box_and) #[a[0]!, (← inferType H).appArg!, a[2]!, a[3]!, H,
      a[5]!, a[6]!, p.1, q.1, ψ, h, p.2, q.2]
  let g :: gs := proved.reverse | throwError "no clause"
  let whole ← gs.foldlM (init := g) fun acc g => do
    let ψ := all [g.1, acc.1]
    return (ψ, ← join ψ g acc (← `(fun _ h₁ h₂ => ⟨h₁, h₂⟩)))
  -- each clause's proof in the proved conjunction, and `post`'s from them
  let rec places (φ : Expr) (t : Term) : MetaM (List (Expr × Term)) := do
    unless φ.isAppOfArity ``Fml.and 4 do return [(φ, t)]
    return (← places (φ.getArg! 2) (← `($t.1))) ++ (← places (φ.getArg! 3) (← `($t.2)))
  let known ← places whole.1 (← `(h))
  let find (ψ : Expr) : TermElabM Term := do
    let some (_, t) := known.find? (·.1 == ψ) | throwError "lost clause:{indentExpr ψ}"
    return t
  let rec shape (ψ : Expr) : TermElabM Term := do
    let ψ ← whnfR ψ
    if ψ.isAppOfArity ``Fml.and 4 then
      return ← `(⟨$(← shape (ψ.getArg! 2)), $(← shape (ψ.getArg! 3))⟩)
    let some (l, r, t) ← easier? ψ | find ψ
    t (← find l) (← find r)
  discard <| add name (valid e) (← join post whole whole (← `(fun _ h _ => $(← shape post))))

end Solidity.Examples.Stress.NftMarketplace
