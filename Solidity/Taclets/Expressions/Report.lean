import Solidity.Taclets.Expressions.Derived1
import Solidity.Taclets.Expressions.Derived2
import Solidity.Taclets.Expressions.Derived3
import Solidity.Taclets.Expressions.Refuted
import Solidity.Taclets.Common.Settled

/-! What is derived of `taclets/Expressions.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`),
refuted when `f.refuted : ¬ ⊢ f.problem` does (`Refuted.lean`).
Pending: `unprovableZeroPowerWideExponent` is false (`0 ** 4294967296` is `0`) but
`sol_refute` cannot evaluate the power (`Int.pow` by unary recursion); the four boxes need
closer cases for `tdiv`, a symbolic `**` and `>>` bounds. -/

/--
info: 111 functions: 104 derived, 5 pending, 2 other
refuted unprovableStorageShortCircuitMutation
refuted unprovableShiftLeftKeepsWideValue
pending:
unprovableZeroPowerWideExponent signedDivisionNegativeDividendBounds signedDivisionNegativeDivisorBounds powerSymbolicBase shiftSymbolicAmount
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.Expressions

namespace Solidity.Taclets

open Solidity

/-- Settled so far: every obligation of `Solkey.Taclets.Expressions.problems` but the five
pending, in its order, derived or refuted (`Refuted.lean`). -/
example :
    Settled
    [Solkey.Taclets.Expressions.additionBothStorage.problem,
     Solkey.Taclets.Expressions.additionSimple.problem,
     Solkey.Taclets.Expressions.additionStorageRead.problem,
     Solkey.Taclets.Expressions.divisionSimple.problem,
     Solkey.Taclets.Expressions.greaterEqualSimple.problem,
     Solkey.Taclets.Expressions.greaterThanSimple.problem,
     Solkey.Taclets.Expressions.lessEqualSimple.problem,
     Solkey.Taclets.Expressions.lessThanSimple.problem,
     Solkey.Taclets.Expressions.logicalAndSimple.problem,
     Solkey.Taclets.Expressions.logicalAndShortCircuitRhs.problem,
     Solkey.Taclets.Expressions.logicalAndStorageAssignment.problem,
     Solkey.Taclets.Expressions.logicalOrStorageAssignment.problem,
     Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.problem,
     Solkey.Taclets.Expressions.logicalNotSimple.problem,
     Solkey.Taclets.Expressions.logicalOrSimple.problem,
     Solkey.Taclets.Expressions.logicalOrShortCircuitRhs.problem,
     Solkey.Taclets.Expressions.ternaryCaptureCond.problem,
     Solkey.Taclets.Expressions.ternaryToIf.problem,
     Solkey.Taclets.Expressions.ifUnfold.problem,
     Solkey.Taclets.Expressions.ifElseUnfold.problem,
     Solkey.Taclets.Expressions.ifSplit.problem,
     Solkey.Taclets.Expressions.ifElseSplit.problem,
     Solkey.Taclets.Expressions.ifTrue.problem,
     Solkey.Taclets.Expressions.ifFalse.problem,
     Solkey.Taclets.Expressions.ifElseTrue.problem,
     Solkey.Taclets.Expressions.ifElseFalse.problem,
     Solkey.Taclets.Expressions.ifElseNegated.problem,
     Solkey.Taclets.Expressions.moduloSimple.problem,
     Solkey.Taclets.Expressions.multiplicationSimple.problem,
     Solkey.Taclets.Expressions.notEqualSimple.problem,
     Solkey.Taclets.Expressions.powerSimple.problem,
     Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.problem,
     Solkey.Taclets.Expressions.subtractionSimple.problem,
     Solkey.Taclets.Expressions.subtractionStorageRead.problem,
     Solkey.Taclets.Expressions.unaryMinusSimple.problem,
     Solkey.Taclets.Expressions.uninitialisedLocalsAreDefault.problem,
     Solkey.Taclets.Expressions.arithmeticAssignmentValues.problem,
     Solkey.Taclets.Expressions.arithmeticDiscardKeepsSideEffects.problem,
     Solkey.Taclets.Expressions.arithmeticDiscardKeepsZeroDivisorRevert.problem,
     Solkey.Taclets.Expressions.arithmeticRemainderBoundAllSigns.problem,
     Solkey.Taclets.Expressions.testUnsignedParameterNonnegative.problem,
     Solkey.Taclets.Expressions.additionStorageWrite.problem,
     Solkey.Taclets.Expressions.localArithmeticInRange.problem,
     Solkey.Taclets.Expressions.signedUnaryMinusInRange.problem,
     Solkey.Taclets.Expressions.numberLiteralForms.problem,
     Solkey.Taclets.Expressions.literalRationalFolded.problem,
     Solkey.Taclets.Expressions.literalRationalConstant.problem,
     Solkey.Taclets.Expressions.literalLongConstantFolded.problem,
     Solkey.Taclets.Expressions.localAddAssign.problem,
     Solkey.Taclets.Expressions.localMulAssign.problem,
     Solkey.Taclets.Expressions.localDivAssign.problem,
     Solkey.Taclets.Expressions.localModAssign.problem,
     Solkey.Taclets.Expressions.localPostincrement.problem,
     Solkey.Taclets.Expressions.localPreincrementAssign.problem,
     Solkey.Taclets.Expressions.localPostdecrement.problem,
     Solkey.Taclets.Expressions.localPredecrement.problem,
     Solkey.Taclets.Expressions.localDeclPostdecrement.problem,
     Solkey.Taclets.Expressions.localDeclPredecrement.problem,
     Solkey.Taclets.Expressions.subAssignValueRhsCapture.problem,
     Solkey.Taclets.Expressions.mulAssignValueRhsCapture.problem,
     Solkey.Taclets.Expressions.divAssignValueRhsCapture.problem,
     Solkey.Taclets.Expressions.modAssignValueRhsCapture.problem,
     Solkey.Taclets.Expressions.addAssignStoragePathRhsCapture.problem,
     Solkey.Taclets.Expressions.subAssignStoragePathRhsCapture.problem,
     Solkey.Taclets.Expressions.mulAssignStoragePathRhsCapture.problem,
     Solkey.Taclets.Expressions.divAssignStoragePathRhsCapture.problem,
     Solkey.Taclets.Expressions.modAssignStoragePathRhsCapture.problem,
     Solkey.Taclets.Expressions.addAssignMemoryPathRhsCapture.problem,
     Solkey.Taclets.Expressions.subAssignMemoryPathRhsCapture.problem,
     Solkey.Taclets.Expressions.mulAssignMemoryPathRhsCapture.problem,
     Solkey.Taclets.Expressions.divAssignMemoryPathRhsCapture.problem,
     Solkey.Taclets.Expressions.modAssignMemoryPathRhsCapture.problem,
     Solkey.Taclets.Expressions.boolInequalityCaptureLhs.problem,
     Solkey.Taclets.Expressions.boolInequalityCaptureRhs.problem,
     Solkey.Taclets.Expressions.greaterThanCaptureRhs.problem,
     Solkey.Taclets.Expressions.greaterEqualCaptureLhs.problem,
     Solkey.Taclets.Expressions.greaterEqualCaptureRhs.problem,
     Solkey.Taclets.Expressions.lessEqualCaptureLhs.problem,
     Solkey.Taclets.Expressions.lessEqualCaptureRhs.problem,
     Solkey.Taclets.Expressions.logicalNotCapture.problem,
     Solkey.Taclets.Expressions.unaryMinusCapture.problem,
     Solkey.Taclets.Expressions.multiplicationUnfoldLeft.problem,
     Solkey.Taclets.Expressions.multiplicationUnfoldRight.problem,
     Solkey.Taclets.Expressions.divisionUnfoldLeft.problem,
     Solkey.Taclets.Expressions.divisionUnfoldRight.problem,
     Solkey.Taclets.Expressions.moduloUnfoldLeft.problem,
     Solkey.Taclets.Expressions.moduloUnfoldRight.problem,
     Solkey.Taclets.Expressions.signedDivisionTruncates.problem,
     Solkey.Taclets.Expressions.signedModuloTakesDividendSign.problem,
     Solkey.Taclets.Expressions.powerUnfoldLeft.problem,
     Solkey.Taclets.Expressions.powerUnfoldRight.problem,
     Solkey.Taclets.Expressions.powerUnfoldLeftNarrowExponent.problem,
     Solkey.Taclets.Expressions.powerUnfoldRightNarrowExponent.problem,
     Solkey.Taclets.Expressions.subtractionUnfoldRight.problem,
     Solkey.Taclets.Expressions.parenthesizedRightOperand.problem,
     Solkey.Taclets.Expressions.parenthesizedLeftOperand.problem,
     Solkey.Taclets.Expressions.parenthesizedCondition.problem,
     Solkey.Taclets.Expressions.ternaryToIfStorage.problem,
     Solkey.Taclets.Expressions.ternaryStatementCaptureCond.problem,
     Solkey.Taclets.Expressions.ternaryStatementToIf.problem,
     Solkey.Taclets.Expressions.bitOrValue.problem,
     Solkey.Taclets.Expressions.bitOrNonSimpleOperands.problem,
     Solkey.Taclets.Expressions.localBitwiseAssign.problem,
     Solkey.Taclets.Expressions.localBitwiseAssignNonSimple.problem,
     Solkey.Taclets.Expressions.localBitwiseAssignValue.problem,
     Solkey.Taclets.Expressions.discardedOperators.problem]
    [Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.problem,
     Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.problem] :=
  Settled.of_covered
    (fun φ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.refuted
      · exact Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.refuted) <|
    .cons_derived Solkey.Taclets.Expressions.additionBothStorage.proved <|
    .cons_derived Solkey.Taclets.Expressions.additionSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.additionStorageRead.proved <|
    .cons_derived Solkey.Taclets.Expressions.divisionSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.greaterEqualSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.greaterThanSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.lessEqualSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.lessThanSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.logicalAndSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.logicalAndShortCircuitRhs.proved <|
    .cons_derived Solkey.Taclets.Expressions.logicalAndStorageAssignment.proved <|
    .cons_derived Solkey.Taclets.Expressions.logicalOrStorageAssignment.proved <|
    .cons_refuted (.head _) <|
    .cons_derived Solkey.Taclets.Expressions.logicalNotSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.logicalOrSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.logicalOrShortCircuitRhs.proved <|
    .cons_derived Solkey.Taclets.Expressions.ternaryCaptureCond.proved <|
    .cons_derived Solkey.Taclets.Expressions.ternaryToIf.proved <|
    .cons_derived Solkey.Taclets.Expressions.ifUnfold.proved <|
    .cons_derived Solkey.Taclets.Expressions.ifElseUnfold.proved <|
    .cons_derived Solkey.Taclets.Expressions.ifSplit.proved <|
    .cons_derived Solkey.Taclets.Expressions.ifElseSplit.proved <|
    .cons_derived Solkey.Taclets.Expressions.ifTrue.proved <|
    .cons_derived Solkey.Taclets.Expressions.ifFalse.proved <|
    .cons_derived Solkey.Taclets.Expressions.ifElseTrue.proved <|
    .cons_derived Solkey.Taclets.Expressions.ifElseFalse.proved <|
    .cons_derived Solkey.Taclets.Expressions.ifElseNegated.proved <|
    .cons_derived Solkey.Taclets.Expressions.moduloSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.multiplicationSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.notEqualSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.powerSimple.proved <|
    .cons_refuted (.tail _ (.head _)) <|
    .cons_derived Solkey.Taclets.Expressions.subtractionSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.subtractionStorageRead.proved <|
    .cons_derived Solkey.Taclets.Expressions.unaryMinusSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.uninitialisedLocalsAreDefault.proved <|
    .cons_derived Solkey.Taclets.Expressions.arithmeticAssignmentValues.proved <|
    .cons_derived Solkey.Taclets.Expressions.arithmeticDiscardKeepsSideEffects.proved <|
    .cons_derived Solkey.Taclets.Expressions.arithmeticDiscardKeepsZeroDivisorRevert.proved <|
    .cons_derived Solkey.Taclets.Expressions.arithmeticRemainderBoundAllSigns.proved <|
    .cons_derived Solkey.Taclets.Expressions.testUnsignedParameterNonnegative.proved <|
    .cons_derived Solkey.Taclets.Expressions.additionStorageWrite.proved <|
    .cons_derived Solkey.Taclets.Expressions.localArithmeticInRange.proved <|
    .cons_derived Solkey.Taclets.Expressions.signedUnaryMinusInRange.proved <|
    .cons_derived Solkey.Taclets.Expressions.numberLiteralForms.proved <|
    .cons_derived Solkey.Taclets.Expressions.literalRationalFolded.proved <|
    .cons_derived Solkey.Taclets.Expressions.literalRationalConstant.proved <|
    .cons_derived Solkey.Taclets.Expressions.literalLongConstantFolded.proved <|
    .cons_derived Solkey.Taclets.Expressions.localAddAssign.proved <|
    .cons_derived Solkey.Taclets.Expressions.localMulAssign.proved <|
    .cons_derived Solkey.Taclets.Expressions.localDivAssign.proved <|
    .cons_derived Solkey.Taclets.Expressions.localModAssign.proved <|
    .cons_derived Solkey.Taclets.Expressions.localPostincrement.proved <|
    .cons_derived Solkey.Taclets.Expressions.localPreincrementAssign.proved <|
    .cons_derived Solkey.Taclets.Expressions.localPostdecrement.proved <|
    .cons_derived Solkey.Taclets.Expressions.localPredecrement.proved <|
    .cons_derived Solkey.Taclets.Expressions.localDeclPostdecrement.proved <|
    .cons_derived Solkey.Taclets.Expressions.localDeclPredecrement.proved <|
    .cons_derived Solkey.Taclets.Expressions.subAssignValueRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.mulAssignValueRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.divAssignValueRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.modAssignValueRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.addAssignStoragePathRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.subAssignStoragePathRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.mulAssignStoragePathRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.divAssignStoragePathRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.modAssignStoragePathRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.addAssignMemoryPathRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.subAssignMemoryPathRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.mulAssignMemoryPathRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.divAssignMemoryPathRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.modAssignMemoryPathRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.boolInequalityCaptureLhs.proved <|
    .cons_derived Solkey.Taclets.Expressions.boolInequalityCaptureRhs.proved <|
    .cons_derived Solkey.Taclets.Expressions.greaterThanCaptureRhs.proved <|
    .cons_derived Solkey.Taclets.Expressions.greaterEqualCaptureLhs.proved <|
    .cons_derived Solkey.Taclets.Expressions.greaterEqualCaptureRhs.proved <|
    .cons_derived Solkey.Taclets.Expressions.lessEqualCaptureLhs.proved <|
    .cons_derived Solkey.Taclets.Expressions.lessEqualCaptureRhs.proved <|
    .cons_derived Solkey.Taclets.Expressions.logicalNotCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.unaryMinusCapture.proved <|
    .cons_derived Solkey.Taclets.Expressions.multiplicationUnfoldLeft.proved <|
    .cons_derived Solkey.Taclets.Expressions.multiplicationUnfoldRight.proved <|
    .cons_derived Solkey.Taclets.Expressions.divisionUnfoldLeft.proved <|
    .cons_derived Solkey.Taclets.Expressions.divisionUnfoldRight.proved <|
    .cons_derived Solkey.Taclets.Expressions.moduloUnfoldLeft.proved <|
    .cons_derived Solkey.Taclets.Expressions.moduloUnfoldRight.proved <|
    .cons_derived Solkey.Taclets.Expressions.signedDivisionTruncates.proved <|
    .cons_derived Solkey.Taclets.Expressions.signedModuloTakesDividendSign.proved <|
    .cons_derived Solkey.Taclets.Expressions.powerUnfoldLeft.proved <|
    .cons_derived Solkey.Taclets.Expressions.powerUnfoldRight.proved <|
    .cons_derived Solkey.Taclets.Expressions.powerUnfoldLeftNarrowExponent.proved <|
    .cons_derived Solkey.Taclets.Expressions.powerUnfoldRightNarrowExponent.proved <|
    .cons_derived Solkey.Taclets.Expressions.subtractionUnfoldRight.proved <|
    .cons_derived Solkey.Taclets.Expressions.parenthesizedRightOperand.proved <|
    .cons_derived Solkey.Taclets.Expressions.parenthesizedLeftOperand.proved <|
    .cons_derived Solkey.Taclets.Expressions.parenthesizedCondition.proved <|
    .cons_derived Solkey.Taclets.Expressions.ternaryToIfStorage.proved <|
    .cons_derived Solkey.Taclets.Expressions.ternaryStatementCaptureCond.proved <|
    .cons_derived Solkey.Taclets.Expressions.ternaryStatementToIf.proved <|
    .cons_derived Solkey.Taclets.Expressions.bitOrValue.proved <|
    .cons_derived Solkey.Taclets.Expressions.bitOrNonSimpleOperands.proved <|
    .cons_derived Solkey.Taclets.Expressions.localBitwiseAssign.proved <|
    .cons_derived Solkey.Taclets.Expressions.localBitwiseAssignNonSimple.proved <|
    .cons_derived Solkey.Taclets.Expressions.localBitwiseAssignValue.proved <|
    .cons_derived Solkey.Taclets.Expressions.discardedOperators.proved <|
    .nil

end Solidity.Taclets
