import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

namespace Solidity.Examples.Lowering.Total.OperationOverflowCheckedNarrow
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {D : Layout}

private def unsignedByte (z : Int) (range : IntTy.u8.lo ≤ z ∧ z ≤ IntTy.u8.hi) :
    Candidate.SVal D (.int .u8) := embed (.int z range)

/-- The arithmetic succeeds natively. Narrowing its reached result recovers
exactly the existing checked Source arithmetic panic. -/
theorem narrow_sum_panics_in_source_view :
    let op : StageOperation D (.int .u8) := .binary .add (unsignedByte 255 (by decide)) (unsignedByte 1 (by decide))
    op.evalNative true = some (.ok (.wideInt false (.int 256 (by decide)))) ∧
      op.sourceViewCheckedNarrow = some (panic .arithmetic) := ⟨rfl, rfl⟩

private def i8 : IntTy := ⟨true, 8, by decide⟩

theorem signed_division_distinguishes_narrow_overflow_and_zero :
    let dividend : Candidate.SVal D (.int i8) := .wideInt true (.int (-128) (by decide))
    let minusOne : Candidate.SVal D (.int i8) := embed (.int (-1) (by decide))
    let zero : Candidate.SVal D (.int i8) := embed (.int 0 (by decide))
    (StageOperation.binary .div dividend minusOne).sourceViewCheckedNarrow = some (panic .arithmetic) ∧
      (StageOperation.binary .div dividend zero).sourceViewCheckedNarrow = some (panic .divZero) := ⟨rfl, rfl⟩

theorem narrow_bump_keeps_its_in_range_value :
    let original : Candidate.SVal D (.int .u8) := .wideInt true (.int 16 (by decide))
    (StageOperation.bump true original).sourceViewCheckedNarrow = some (.ok (.int 17 (by decide))) := rfl

#print axioms sourceCheckedNarrow_intRes
#print axioms StageOperation.toNative_of_project
#print axioms Operation.widenInteger_checked_source
#print axioms StageOperation.checkedNarrow_source
#print axioms narrow_sum_panics_in_source_view
#print axioms signed_division_distinguishes_narrow_overflow_and_zero
#print axioms narrow_bump_keeps_its_in_range_value

end Solidity.Examples.Lowering.Total.OperationOverflowCheckedNarrow
