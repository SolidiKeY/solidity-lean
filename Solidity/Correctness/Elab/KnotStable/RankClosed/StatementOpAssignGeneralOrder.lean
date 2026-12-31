import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.WrapAssign

/-! `opAssignOther` supplies the non-native operator assignment field of
`StatementCasesV2.StatementFamilies` from three site comparisons. Both operands
are prepared and hoisted at the statement reader. The rewritten assignment at
that reader is compared when narrowing succeeds with an outer call. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementOpAssignGeneralOrder

open Semantics ElabV2 ElabAgree
open AnyHoistV2 (WithinV2 low_hoistsV2)
open StmtArmConditional (StmtSelectedDecreasesAt)
open StmtDecreases (Prepared Rewrites isCall opAssign_every)
open HoistCallTailDecreases (Output Requests)

variable [FreshNames] {α : Type} [WellFoundedRelation α]

/-- Comparisons at the two prepared operands and the rewritten assignment. -/
structure SiteComparisons (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) : Prop where
  left : ∀ (op : BinOp) l r sc Γ l' r', op.hasCompoundAssign = false →
    Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
    ∀ i, Requests C R l' i → WellFoundedRelation.rel (p i sc) (p (.stmt (.opAssign op l r)) sc)
  right : ∀ (op : BinOp) l r sc Γ l' r', op.hasCompoundAssign = false →
    Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
    ∀ i, Requests C R r' i → WellFoundedRelation.rel (p i sc) (p (.stmt (.opAssign op l r)) sc)
  rewritten : ∀ (op : BinOp) l r sc Γ l' r', op.hasCompoundAssign = false → Rewrites op = true →
    Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
    ∀ l₂ r₂ Γ' e, R l' l₂ → Output R r' r₂ →
      narrowWrapNode C sc.unchecked Γ' (.binop op l₂ r₂) = .ok e → isCall e = true →
      WellFoundedRelation.rel (p (.stmt (.assign l₂ e)) sc) (p (.stmt (.opAssign op l r)) sc)

variable [DecidableRel (WellFoundedRelation.rel (α := α))]
  {C : Contract} {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → α}

/-- The decrease for `StatementCasesV2.StatementFamilies.opAssignOther`. -/
theorem opAssignOther (out : WithinV2 C R p) (sites : SiteComparisons C R p) :
    ∀ (op : BinOp) l r, op.hasCompoundAssign = false → ∀ sc st memo,
      StmtSelectedDecreasesAt C p (.opAssign op l r) sc st memo := by
  intro op l r other sc st memo
  refine opAssign_every op l r sc st memo fun l' r' prep =>
    ⟨low_hoistsV2 out (sites.left op l r sc _ l' r' other prep),
      low_hoistsV2 out (sites.right op l r sc _ l' r' other prep), ?_⟩
  rintro rewrites l₂ r₁ r₂ Γ' e ⟨scL, stL, memoL, PL, stL', memoL', leftRun⟩
    ⟨scR, stR, memoR, PR, stR', memoR', rightRun⟩ kept narrow called _ _
  have target : R l' l₂ := out l' scL (PL, l₂) ⟨stL, memoL, stL', memoL', leftRun⟩
  have value : Output R r' r₂ := by
    rcases kept with rfl | named
    · exact .inr (out r' scR (PR, r₂) ⟨stR, memoR, stR', memoR', rightRun⟩)
    · exact .inl named
  exact Prod.Lex.right _ (sites.rewritten op l r sc _ l' r' other rewrites prep
    l₂ r₂ Γ' e target value narrow called)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementOpAssignGeneralOrder.opAssignOther' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms opAssignOther

end Solidity.ElabKnotLaws.RankClosed.StatementOpAssignGeneralOrder
