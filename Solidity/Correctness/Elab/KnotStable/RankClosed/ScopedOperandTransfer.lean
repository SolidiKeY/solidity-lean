import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySpreadStatement
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTryRoom
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTupleLast
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedScopedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert

/-!
# Ordinary scoped operands at the original reader

The membership carried by ScopedRequest.operand suffices at both declared and undeclared callees.
The parent can also be structural. Depth uses the premise that a call parent is an ordinary
(non-encoder) call. The transfer through the inserted rank exposes the exact comparison of the
front component and the strict comparison of the replacement last component at a full tie.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ScopedOperandTransfer

open Semantics ElabV2 ElabV3
open ElabAgree.HoistBuiltinDecreases (operands)
open DispatchReserve (Scheme value)
open RankInsert (Low inserted)
open StatementLexLift (Stays stays_nat_iff)

local notation "lex" => TailLexLift.pair

variable {C : Contract} {sc : ElabScope} {e a : RawExpr}
variable {S T : ElabScope → Scheme} {wide : ElabScope → String → Nat}

/-- A call parent does not reset expression depth. Structural parents meet this vacuously. -/
def Ordinary (e : RawExpr) : Prop :=
  ∀ f args, e = .call f args → EntryLastComponent.encoder f = false

/-- At a hoist the spread is precisely the wide count of its expression. The direct-child
bound uses the maximum over the children and is independent of every name charge. -/
theorem spread_stays (member : a ∈ operands e) :
    EntryEnumNames.spread wide (.hoist a) sc ≤ EntryEnumNames.spread wide (.hoist e) sc := by
  simpa only [EntryEnumNames.spread, DispatchReserve.charged, LoopCodings.most, Nat.max_zero] using
    (EntrySpreadStatement.conditions (c := wide sc)).part e a (BuiltinCodings.operand_part member)

/-- Subtracting a common floor preserves the direct-child comparison at the same reader. -/
theorem comp_stays {g : ElabScope → RawExpr → Nat} {floor : Nat}
    (conditions : TryPushCodings.Conditions (g sc)) (member : a ∈ operands e) :
    EntryTailDispatch.comp g floor (.hoist a) sc ≤ EntryTailDispatch.comp g floor (.hoist e) sc :=
  Nat.sub_le_sub_right
    (Nat.le_trans (TryPushCodings.le_most (BuiltinCodings.operand_part member)) (conditions.part e)) floor

/-- The floored call-tail components and the expression payment for powers do not rise. -/
theorem tail_stays (member : a ∈ operands e) :
    EntryTailDispatch.leading (.hoist a) sc ≤ EntryTailDispatch.leading (.hoist e) sc ∧
    EntryTailDispatch.calls (.hoist a) sc ≤ EntryTailDispatch.calls (.hoist e) sc ∧
    EntryTailDispatch.loops (.hoist a) sc ≤ EntryTailDispatch.loops (.hoist e) sc :=
  ⟨comp_stays EntryTailDispatch.leading_covers.toConditions member,
    comp_stays EntryTailDispatch.calls_covers.toConditions member,
    part_potential_le _ _ _ (BuiltinCodings.operand_part member)⟩

/-- The call-tail prefix preserves any trailing drop. At a tie of its three components a
strict drop of the trailing rank is necessary. -/
theorem tail_iff {γ : Type} [WellFoundedRelation γ] {last : Call → ElabScope → γ}
    (member : a ∈ operands e) :
    Low (EntryTailDispatch.rank last) (.hoist a) sc (.hoist e) sc ↔
      (EntryTailDispatch.leading (.hoist a) sc = EntryTailDispatch.leading (.hoist e) sc →
        EntryTailDispatch.calls (.hoist a) sc = EntryTailDispatch.calls (.hoist e) sc →
        EntryTailDispatch.loops (.hoist a) sc = EntryTailDispatch.loops (.hoist e) sc →
        Low last (.hoist a) sc (.hoist e) sc) := by
  obtain ⟨leading_stays, calls_stays, loops_stays⟩ := tail_stays (sc := sc) member
  simp only [EntryTailDispatch.rank, RankInsert.pair_iff (A := EntryTailDispatch.leading),
    RankInsert.pair_iff (A := EntryTailDispatch.calls), RankInsert.pair_iff (A := EntryTailDispatch.loops),
    stays_nat_iff, leading_stays, calls_stays, loops_stays, true_and]

/-- The raw-prelude component is an expression potential at hoists. -/
theorem prelude_stays {d h : ElabScope → String → Nat} (member : a ∈ operands e) :
    EntryRawPrelude.depth d h (.hoist a) sc ≤ EntryRawPrelude.depth d h (.hoist e) sc :=
  part_potential_le _ _ _ (BuiltinCodings.operand_part member)

/-- Tuple turns, try room, reason level and pass data are statement charges at these requests. -/
theorem statement_charges (room : List RawExpr → Nat) :
    EntryTupleLast.turn (.hoist a) sc = EntryTupleLast.turn (.hoist e) sc ∧
    EntryTryRoom.added room (.hoist a) = EntryTryRoom.added room (.hoist e) ∧
    ReasonTrailing.level (.hoist a) = ReasonTrailing.level (.hoist e) ∧
    PassCostTrailing.data (.hoist a) = PassCostTrailing.data (.hoist e) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The depth component is weakly decreasing at an ordinary operand. -/
theorem depth_stays (member : a ∈ operands e) (ordinary : Ordinary e) :
    Stays (fun i _ => EntryLastComponent.level i) (.hoist a) sc
      (EntryLastComponent.level (.hoist e)) := by
  rcases EntryLastComponent.part_level member ordinary with low | ⟨first, second⟩
  · exact .inl (Prod.lex_def.mpr (.inl low))
  · rcases Nat.lt_or_eq_of_le second with low | same
    · exact .inl (Prod.lex_def.mpr (.inr ⟨first, low⟩))
    · exact .inr (Prod.ext first same)

section Transfer

variable {δ γ : Type} [WellFoundedRelation δ] [WellFoundedRelation γ]
variable {front : Call → ElabScope → δ} {last : Call → ElabScope → γ}

/-- At the unchanged reader, the front must stay. If the front, first scheme, spread,
second scheme and depth all tie, the replacement last component must drop. -/
theorem inserted_iff (C : Contract) (member : a ∈ operands e) (ordinary : Ordinary e) :
    Low (inserted front (value S) (EntryEnumNames.spread wide) (value T)
      (lex (fun i _ => EntryLastComponent.level i) last)) (.hoist a) sc (.hoist e) sc ↔
      Stays front (.hoist a) sc (front (.hoist e) sc) ∧
      (front (.hoist a) sc = front (.hoist e) sc →
        value S (.hoist a) sc = value S (.hoist e) sc →
        EntryEnumNames.spread wide (.hoist a) sc = EntryEnumNames.spread wide (.hoist e) sc →
        value T (.hoist a) sc = value T (.hoist e) sc →
        EntryLastComponent.level (.hoist a) = EntryLastComponent.level (.hoist e) →
        Low last (.hoist a) sc (.hoist e) sc) := by
  rw [RankInsert.inserted_iff (RaisedScopedEntry.operand_below (C := C) member)]
  constructor
  · exact fun ⟨front_stays, suffix⟩ => ⟨front_stays, fun front_tie first_tie spread_tie payment_tie =>
      (RankInsert.pair_iff.mp ((suffix front_tie first_tie).2 spread_tie payment_tie)).2⟩
  · exact fun ⟨front_stays, last_drops⟩ => ⟨front_stays, fun front_tie first_tie =>
      ⟨stays_nat_iff.mpr (spread_stays member), fun spread_tie payment_tie =>
        RankInsert.pair_iff.mpr ⟨depth_stays member ordinary,
          last_drops front_tie first_tie spread_tie payment_tie⟩⟩⟩

/-- Keeping the landed last component discharges the full-tie obligation. Only non-rise of
the front remains in this instance. -/
theorem inserted_refined_iff (C : Contract) (member : a ∈ operands e) (ordinary : Ordinary e) :
    Low (inserted front (value S) (EntryEnumNames.spread wide) (value T)
      (lex (fun i _ => EntryLastComponent.level i) (FreshCallValue.refined C)))
      (.hoist a) sc (.hoist e) sc ↔ Stays front (.hoist a) sc (front (.hoist e) sc) := by
  rw [inserted_iff C member ordinary]
  refine and_iff_left fun _ first_tie _ payment_tie _ => ?_
  exact (RankInsert.pair_iff.mp (RaisedScopedEntry.operand_below (C := C) (S := S) (T := T) member)).2
    (Prod.ext first_tie payment_tie)

end Transfer

/-- The non-rising call-tail prefix and raw-prelude charge can both be used with the
inserted rank that retains the landed strict tie-breaker. -/
theorem tail_inserted_refined (C : Contract) (d h : ElabScope → String → Nat)
    (member : a ∈ operands e) (ordinary : Ordinary e) :
    Low (EntryTailDispatch.rank (inserted (EntryRawPrelude.depth d h) (value S)
      (EntryEnumNames.spread wide) (value T)
      (lex (fun i _ => EntryLastComponent.level i) (FreshCallValue.refined C))))
      (.hoist a) sc (.hoist e) sc :=
  (tail_iff member).mpr fun _ _ _ =>
    (inserted_refined_iff C member ordinary).mpr (stays_nat_iff.mpr (prelude_stays member))
end Solidity.ElabKnotLaws.RankClosed.ScopedOperandTransfer
