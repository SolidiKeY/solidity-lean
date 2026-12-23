import Solidity.Taclets.Common.Settled
import Solidity.Taclets.Expressions.Derived1
import Solidity.Taclets.Expressions.Derived2
import Solidity.Taclets.Expressions.Derived3
import Solidity.Taclets.Expressions.Refuted
import Solidity.Taclets.Remaining.ExpressionsBounds
import Solidity.Taclets.Remaining.ZeroPowerRefuted

/-! The `Expressions` conjunct of `Solidity.Goals.solkeyTacletsDerived`: every obligation
of `Solkey.Taclets.Expressions.problems` is derived, except the three listed, which are
refuted; the chain follows the order of `problems`. -/

namespace Solidity.Taclets.Expressions

open Solidity

theorem settled : Settled Solkey.Taclets.Expressions.problems
    [Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.problem,
     Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.problem,
     Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.problem] :=
  Settled.of_covered
    (fun _ h => by cases h with
      | head => exact Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.refuted
      | tail _ h => cases h with
        | head => exact Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.refuted
        | tail _ h => cases h with
          | head => exact Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.refuted
          | tail _ h => nomatch h) <|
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
    .cons_refuted (.tail _ (.tail _ (.head _))) <|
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
    .cons_derived Solkey.Taclets.Expressions.signedDivisionNegativeDividendBounds.proved <|
    .cons_derived Solkey.Taclets.Expressions.signedDivisionNegativeDivisorBounds.proved <|
    .cons_derived Solkey.Taclets.Expressions.powerSymbolicBase.proved <|
    .cons_derived Solkey.Taclets.Expressions.shiftSymbolicAmount.proved <|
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

/--
info: 'Solidity.Taclets.Expressions.settled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms settled

end Solidity.Taclets.Expressions
