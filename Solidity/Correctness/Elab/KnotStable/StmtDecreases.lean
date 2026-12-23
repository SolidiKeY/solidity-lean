import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Certificate

/-! Decreases of the Stmt arm from inequalities on the potential. `StmtBounds p`
speaks of `p`, raw syntax and scopes only; each theorem below supplies a
certificate that follows production and concludes `StmtSelectedDecreasesAt`.

This neither defines `rankV3` nor proves `Solidity.Goals.elabKernelTotal`, and
`StmtSelectedDecreases` itself is not concluded: only the entries named by the
theorems are. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence StmtArmConditional

/-- Inequalities on the potential alone, at the readers production uses. -/
structure StmtBounds (p : Call → ElabScope → Nat) : Prop where
  /-- A block's statements, at its body reader. -/
  block : ∀ ss sc, ∀ t ∈ ss, p (.stmt t) {sc with top := false} < p (.stmt (.block ss)) sc
  /-- Unchecked bodies are entered after their pure lowering. -/
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    p (.stmt t) {sc with unchecked := true, top := false} < p (.stmt (.unchecked ss)) sc
  /-- Checked bodies are entered with their mode recorded, unless the nesting is refused. -/
  checked : ∀ o ss sc, sc.overflow = none ∨ sc.overflow = some o → ∀ t ∈ ss,
    p (.stmt t) {sc with overflow := some o, top := false} < p (.stmt (.checked o ss)) sc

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

theorem block (b : StmtBounds p) (ss : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C p (.block ss) sc st memo :=
  block_below _ _ ss sc st memo fun t ht _ _ =>
    under_branch rfl rfl rfl (b.block ss sc t ht)

/-- `unchecked { ss }`: a refused lowering reaches nothing. -/
theorem unchecked (b : StmtBounds p) (ss : List RawStmt) (sc st memo) :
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
theorem checked (b : StmtBounds p) (o : OFMode) (ss : List RawStmt) (sc st memo) :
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

end Solidity.ElabAgree.StmtDecreases
