import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

namespace Solidity.Examples.Lowering.Total.OperationOverflowNativeArithmetic
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {D : Layout}

private def u8 (z : Int) (h : IntTy.u8.lo ≤ z ∧ z ≤ IntTy.u8.hi) : Candidate.SVal D (.int .u8) :=
  embed (.int z h)

private def i8 : IntTy := ⟨true, 8, by decide⟩

private def divideSignedMinimum : StageOperation D (.int i8) :=
  .binary .div (embed (.int (-128) (by decide))) (embed (.int (-1) (by decide)))

/-- The arithmetic succeeds at 256 bits even though early projection would
lose the value. The later narrow check owns that boundary. -/
theorem narrow_overflow_retains_native_sum :
    let op : StageOperation D (.int .u8) := .binary .add (u8 255 (by decide)) (u8 1 (by decide))
    let value : Candidate.SVal D (.int .u8) := .wideInt false (.int 256 (by decide))
    op.evalNative true = some (.ok value) ∧ project value = none := ⟨rfl, rfl⟩

theorem narrow_signed_division_retains_native_result :
    (divideSignedMinimum (D := D)).evalNative true =
      some (.ok (.wideInt true (.int 128 (by decide)))) := rfl

/-- Bumping an already pending value and shifting it again require neither
new operand evaluation nor projection to the original width. -/
theorem pending_operands_can_be_bumped_and_shifted :
    let pending : Candidate.SVal D (.int .u8) := .wideInt false (.int 256 (by decide))
    let bump := StageOperation.bump true pending
    let shift := StageOperation.shift .shl 2 pending
    bump.evalNative true = some (.ok (.wideInt false (.int 257 (by decide)))) ∧
      shift.evalNative true = some (.ok (.wideInt false (.int 1024 (by decide)))) := ⟨rfl, rfl⟩

theorem native_overflow_checks_or_wraps :
    let maximum : Candidate.SVal D (.int .u256) := embed (.int IntTy.u256.hi (by decide))
    let op := StageOperation.binary .add maximum (embed (.int 1 (by decide)))
    op.evalNative true = some (panic .arithmetic) ∧
      op.evalNative false = some (.ok (.wideInt false (.int 0 (by decide)))) := ⟨rfl, rfl⟩

theorem arithmetic_error_and_unavailable_transport_preserve_state
    {E : Env} {Γ : RCtx} (s : StageState E Γ) :
    let divide : StageOperation E.layout (.int .u8) := .binary .div (u8 1 (by decide)) (u8 0 (by decide))
    let wrongSign : Candidate.SVal E.layout (.int .u8) := .wideInt true (.int (-1) (by decide))
    (divide.evalNativeM true).run s = (.error (.source (.revert (panicData .divZero))), s) ∧
      ((StageOperation.unary .neg wrongSign).evalNativeM true).run s = (.ok none, s) := ⟨rfl, rfl⟩

#print axioms widenNativeInteger_key
#print axioms nativeOperand_sameSigned
#print axioms nativeOperand_wide_key
#print axioms Operation.embed_evalNative
#print axioms StageOperation.evalNativeM_run
#print axioms narrow_overflow_retains_native_sum
#print axioms narrow_signed_division_retains_native_result
#print axioms pending_operands_can_be_bumped_and_shifted
#print axioms native_overflow_checks_or_wraps
#print axioms arithmetic_error_and_unavailable_transport_preserve_state

end Solidity.Examples.Lowering.Total.OperationOverflowNativeArithmetic
