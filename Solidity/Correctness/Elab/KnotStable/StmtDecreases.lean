import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Own

/-! Decreases of the Stmt arm from inequalities on the potential. `StmtBounds C p`
speaks of `p`, raw syntax, scopes and the outcomes of pure passes (at any typing
context); each theorem below supplies a certificate that follows
production and concludes `StmtSelectedDecreasesAt`.

This neither defines `rankV3` nor proves `Solidity.Goals.elabKernelTotal`, and
`StmtSelectedDecreases` itself is not concluded: only the entries named by the
theorems are. An own expression must be `quiet` after the passes: otherwise the
hoister elaborates generated statements, and some of their bounds need the size
of an earlier hoist's output. Not treated here: every other statement family. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence StmtArmConditional

/-- Inequalities on the potential, at the readers production uses. -/
structure StmtBounds [FreshNames] (C : Contract) (p : Call → ElabScope → Nat) : Prop where
  /-- A block's statements, at its body reader. -/
  block : ∀ ss sc, ∀ t ∈ ss, p (.stmt t) {sc with top := false} < p (.stmt (.block ss)) sc
  /-- A conditional's branch statements, at their body reader. -/
  branch : ∀ c t e sc, ∀ s, s ∈ t ∨ s ∈ e →
    p (.stmt s) {sc with top := false} < p (.stmt (.ite c t e)) sc
  /-- Unchecked bodies are entered after their pure lowering. -/
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    p (.stmt t) {sc with unchecked := true, top := false} < p (.stmt (.unchecked ss)) sc
  /-- Checked bodies are entered with their mode recorded, unless the nesting is refused. -/
  checked : ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    p (.stmt t) {sc with overflow := some o, top := false} < p (.stmt (.checked o ss)) sc
  /-- A conditional's, `require`'s or `assert`'s condition, after the pure
  preprocessing, when `quiet`, hands only smaller calls to the knot, at the same reader. -/
  own : ∀ s s' Γ sc, (s matches .ite .. | .require _ | .assert _) = true → Prepared C sc Γ s s' →
    ∀ e ∈ s'.exprs, quiet e = true → ∀ r ∈ requests C e, p (.hoist r) sc < p (.stmt s) sc

variable (C : Contract)

/-- The sites admitted below a statement entry at the weighted rank. -/
def Under (p : Call → ElabScope → Nat) (s : RawStmt) (sc : ElabScope) (site : DecodeSite) : Prop :=
  WellFoundedRelation.rel (ElabV3.weightedRank C p site.entry site.scope)
    (ElabV3.weightedRank C p (.stmt s) sc)

variable {C} {p : Call → ElabScope → Nat}

/-- A branch reader never raises the scope part of the rank, so a smaller
potential is enough. -/
theorem under_branch {s t : RawStmt} {sc sc' : ElabScope} {st memo}
    (top : sc'.top = false) (recs : sc'.recs = sc.recs) (funs : sc'.funs = sc.funs)
    (h : p (.stmt t) sc' < p (.stmt s) sc) : Under C p s sc ⟨.stmt t, sc', st, memo⟩ := by
  have same : sc'.callRank C false = ({sc with top := false} : ElabScope).callRank C false :=
    callRank_eq C (sc := {sc with top := false}) top recs funs false
  change WellFoundedRelation.rel (sc'.callRank C false, p (.stmt t) sc')
    (sc.callRank C false, p (.stmt s) sc)
  rw [same]
  rcases callRank_branch C sc with e | l
  · rw [e]; exact Prod.Lex.right _ h
  · exact Prod.Lex.left _ _ l

variable [FreshNames]

/-- `{ ss }`, at every knot. -/
theorem block_below (k : DecodeKnot C) (B : DecodeSite → Prop) (ss : List RawStmt) (sc st memo)
    (h : ∀ t ∈ ss, ∀ st memo, B ⟨.stmt t, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.block ss))) sc st memo :=
  .transfer (fun K => knotF_block C K ss sc st memo) (branch_below ss sc st memo h)

theorem block (b : StmtBounds C p) (ss : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C p (.block ss) sc st memo :=
  block_below _ _ ss sc st memo fun t ht _ _ =>
    under_branch rfl rfl rfl (b.block ss sc t ht)

/-- `unchecked { ss }`: a refused lowering reaches nothing. -/
theorem unchecked (b : StmtBounds C p) (ss : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C p (.unchecked ss) sc st memo := by
  change Below C _ (Under C p (.unchecked ss) sc) _ sc st memo
  cases lowered : uncheckStmts ss with
  | error err =>
    exact .transfer (G := fun _ => throw err)
      (fun K => by rw [StmtConditional.knotF_unchecked, lowered]; rfl) (.const _ sc st memo)
  | ok body =>
    refine .transfer (G := fun K => withReader (fun sc : ElabScope => {sc with unchecked := true})
        (elabBranchWith C (fun t => K (.stmt t)) body))
      (fun K => by rw [StmtConditional.knotF_unchecked, lowered]; rfl) ?_
    exact .reader _ (branch_below body _ st memo fun t ht _ _ =>
      under_branch rfl rfl rfl (b.unchecked ss body sc lowered t ht))

/-- `checked { ss }`: the reader's own mode, the entered mode, or a refused nesting. -/
theorem checked (b : StmtBounds C p) (o : OFMode) (ss : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C p (.checked o ss) sc st memo := by
  change Below C _ (Under C p (.checked o ss) sc) _ sc st memo
  cases mode : sc.overflow with
  | none =>
    refine .transfer (G := fun K => withReader (fun sc : ElabScope => {sc with overflow := some o})
        (elabBranchWith C (fun t => K (.stmt t)) ss) >>= fun P =>
          (pure (P.flatMap (SStmt.withOF o (sc.selfFrame || sc.retainFailureData))) : ElabM (SProg C)))
      (fun K => by rw [StmtConditional.knotF_checked, mode]; rfl) ?_
    exact .bind (.reader _ (branch_below ss _ st memo fun t ht _ _ =>
      under_branch rfl rfl rfl (b.checked o ss sc (.inl mode) t ht))) fun _ _ _ _ => .const _ sc _ _
  | some o' =>
    by_cases same : (o' == o) = true
    · exact .transfer (fun K => by rw [StmtConditional.knotF_checked, mode]; simp only [same, if_true])
        (branch_below ss sc st memo fun t ht _ _ => under_branch rfl rfl rfl (by
          have own : sc.overflow = some o := by rw [mode, eq_of_beq same]
          have h := b.checked o ss sc (.inr own) t ht
          rwa [← own] at h))
    · exact .transfer (G := fun _ => throw
          "`checked { … }` and `ignoringOverflow { … }` do not nest in each other")
        (fun K => by rw [StmtConditional.knotF_checked, mode]; simp only [same]; rfl)
        (.const _ sc st memo)

/-- Requests of a prepared own expression, at the entry's reader. -/
theorem own_under (b : StmtBounds C p) {s s' : RawStmt} {sc : ElabScope} {Γ : ECtx}
    (one : (s matches .ite .. | .require _ | .assert _) = true) (prep : Prepared C sc Γ s s')
    {e r : RawExpr} (he : e ∈ s'.exprs) (hq : quiet e = true)
    (hr : r ∈ requests C e) (st memo) :
    Under C p s sc ⟨.hoist r, sc, st, memo⟩ :=
  Prod.Lex.right _ (b.own s s' Γ sc one prep e he hq r hr)

/-- `if (c) t else e` whose prepared condition is `quiet`. The branches are
unrestricted; a condition that generates statements is not covered. -/
theorem conditional (b : StmtBounds C p) (c : RawExpr) (t e : List RawStmt) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.ite c t e) (.ite c' t e) → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.ite c t e) sc st memo :=
  ite_below c t e sc st memo
    (fun c' prep => ⟨calm c' prep, fun _ hr => own_under b rfl prep (by simp [RawStmt.exprs]) (calm c' prep) hr⟩)
    fun s hs _ _ => under_branch rfl rfl rfl (b.branch c t e sc s hs)

/-- `require(c);` whose prepared condition is `quiet`. -/
theorem require (b : StmtBounds C p) (c : RawExpr) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.require c) (.require c') → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.require c) sc st memo :=
  require_below c sc st memo fun c' prep =>
    ⟨calm c' prep, fun _ hr => own_under b rfl prep (by simp [RawStmt.exprs]) (calm c' prep) hr⟩

/-- `assert(c);` whose prepared condition is `quiet`. -/
theorem assert (b : StmtBounds C p) (c : RawExpr) (sc st memo)
    (calm : ∀ c', Prepared C sc st.1 (.assert c) (.assert c') → quiet c' = true) :
    StmtSelectedDecreasesAt C p (.assert c) sc st memo :=
  assert_below c sc st memo fun c' prep =>
    ⟨calm c' prep, fun _ hr => own_under b rfl prep (by simp [RawStmt.exprs]) (calm c' prep) hr⟩

end Solidity.ElabAgree.StmtDecreases
