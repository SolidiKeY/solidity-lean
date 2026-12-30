import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.PushWrap

/-! Selected-site decreases for unchecked push updates in a well-founded order.
`pushOpAssignUnchecked` and `pushIncDecUnchecked` reuse the certificates for the
statements emitted after `Passed` preprocessing, at the original reader.
`WithinV2` is part of the measured-knot interface. These two certificates
record statement callbacks, so the comparisons are on the `Pushes` candidates. -/

namespace Solidity.ElabKnotLaws.RankClosed.StatementUncheckedPushGeneralOrder

open Semantics ElabV2 ElabAgree.StmtDecreases
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open AnyHoistV2 (WithinV2)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α}

/-- The captures and pushes emitted by `b.push() op= r;` in an unchecked scope
decrease if every candidate at the prepared operands decreases. -/
theorem pushOpAssignUnchecked (_out : WithinV2 C R p) (op : BinOp) (b r : RawExpr)
    (sc st memo) (wraps : sc.unchecked = true)
    (low : ∀ Γ b' r', Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r') →
      ∀ t, Pushes op b' r' t →
        WellFoundedRelation.rel (p (.stmt t) sc) (p (.stmt (.pushOpAssign op b r)) sc)) :
    StmtSelectedDecreasesAt C p (.pushOpAssign op b r) sc st memo :=
  pushWrap_below op b r sc st memo wraps fun b' r' prep t ht _ _ =>
    Prod.Lex.right _ (low _ b' r' prep t ht)

/-- Unchecked increment and decrement use the step operator with the literal
one in the emitted-statement comparison. -/
theorem pushIncDecUnchecked (_out : WithinV2 C R p) (step : IncDec) (b : RawExpr)
    (sc st memo) (wraps : sc.unchecked = true)
    (low : ∀ Γ b', Passed C sc Γ (.pushIncDec step b) (.pushIncDec step b') →
      ∀ t, Pushes (stepOp step) b' (.num 1) t →
        WellFoundedRelation.rel (p (.stmt t) sc) (p (.stmt (.pushIncDec step b)) sc)) :
    StmtSelectedDecreasesAt C p (.pushIncDec step b) sc st memo :=
  pushStep_below step b sc st memo wraps fun b' prep t ht _ _ =>
    Prod.Lex.right _ (low _ b' prep t ht)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementUncheckedPushGeneralOrder.pushOpAssignUnchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushOpAssignUnchecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementUncheckedPushGeneralOrder.pushIncDecUnchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushIncDecUnchecked

end Solidity.ElabKnotLaws.RankClosed.StatementUncheckedPushGeneralOrder
