import Solidity.Solkey.Taclets.Expressions

/-! `taclets/Expressions.sol` derived by `⊢`, part 2 of 3: a function of the same name in
`TestSuite.sol` keeps its proof (`Solidity/TestSuite/Derived*.lean`). -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.Expressions.arithmeticDiscardKeepsSideEffects.proved : ⊢ Solkey.Taclets.Expressions.arithmeticDiscardKeepsSideEffects.problem := by sol_prove
theorem Solkey.Taclets.Expressions.arithmeticDiscardKeepsZeroDivisorRevert.proved : ⊢ Solkey.Taclets.Expressions.arithmeticDiscardKeepsZeroDivisorRevert.problem := by sol_prove
theorem Solkey.Taclets.Expressions.arithmeticRemainderBoundAllSigns.proved : ⊢ Solkey.Taclets.Expressions.arithmeticRemainderBoundAllSigns.problem := by
  sol_prove (steps := 128)
  sol_leaf
  sol_close
theorem Solkey.Taclets.Expressions.testUnsignedParameterNonnegative.proved : ⊢ Solkey.Taclets.Expressions.testUnsignedParameterNonnegative.problem := by sol_prove
theorem Solkey.Taclets.Expressions.additionStorageWrite.proved : ⊢ Solkey.Taclets.Expressions.additionStorageWrite.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localArithmeticInRange.proved : ⊢ Solkey.Taclets.Expressions.localArithmeticInRange.problem := by sol_prove
theorem Solkey.Taclets.Expressions.signedUnaryMinusInRange.proved : ⊢ Solkey.Taclets.Expressions.signedUnaryMinusInRange.problem := by sol_prove
theorem Solkey.Taclets.Expressions.numberLiteralForms.proved : ⊢ Solkey.Taclets.Expressions.numberLiteralForms.problem := by sol_prove
theorem Solkey.Taclets.Expressions.literalRationalFolded.proved : ⊢ Solkey.Taclets.Expressions.literalRationalFolded.problem := by sol_prove
theorem Solkey.Taclets.Expressions.literalRationalConstant.proved : ⊢ Solkey.Taclets.Expressions.literalRationalConstant.problem := by sol_prove
theorem Solkey.Taclets.Expressions.literalLongConstantFolded.proved : ⊢ Solkey.Taclets.Expressions.literalLongConstantFolded.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localAddAssign.proved : ⊢ Solkey.Taclets.Expressions.localAddAssign.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localMulAssign.proved : ⊢ Solkey.Taclets.Expressions.localMulAssign.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localDivAssign.proved : ⊢ Solkey.Taclets.Expressions.localDivAssign.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localModAssign.proved : ⊢ Solkey.Taclets.Expressions.localModAssign.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localPostincrement.proved : ⊢ Solkey.Taclets.Expressions.localPostincrement.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localPreincrementAssign.proved : ⊢ Solkey.Taclets.Expressions.localPreincrementAssign.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localPostdecrement.proved : ⊢ Solkey.Taclets.Expressions.localPostdecrement.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localPredecrement.proved : ⊢ Solkey.Taclets.Expressions.localPredecrement.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localDeclPostdecrement.proved : ⊢ Solkey.Taclets.Expressions.localDeclPostdecrement.problem := by sol_prove
theorem Solkey.Taclets.Expressions.localDeclPredecrement.proved : ⊢ Solkey.Taclets.Expressions.localDeclPredecrement.problem := by sol_prove
theorem Solkey.Taclets.Expressions.subAssignValueRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.subAssignValueRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.mulAssignValueRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.mulAssignValueRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.divAssignValueRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.divAssignValueRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.modAssignValueRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.modAssignValueRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.addAssignStoragePathRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.addAssignStoragePathRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.subAssignStoragePathRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.subAssignStoragePathRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.mulAssignStoragePathRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.mulAssignStoragePathRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.divAssignStoragePathRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.divAssignStoragePathRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.modAssignStoragePathRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.modAssignStoragePathRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.addAssignMemoryPathRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.addAssignMemoryPathRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.subAssignMemoryPathRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.subAssignMemoryPathRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.mulAssignMemoryPathRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.mulAssignMemoryPathRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.divAssignMemoryPathRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.divAssignMemoryPathRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Expressions.modAssignMemoryPathRhsCapture.proved : ⊢ Solkey.Taclets.Expressions.modAssignMemoryPathRhsCapture.problem := by sol_prove
