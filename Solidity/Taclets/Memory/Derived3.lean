import Solidity.Solkey.Taclets.Memory
import Solidity.Calculus.Closers

/-! `taclets/Memory.sol` derived by `⊢`, part 3 of 4 in the order of `problems`: a function named as a `TestSuite.sol` one
keeps its proof script (`Solidity/TestSuite/Derived*.lean`). -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.Memory.testMemoryNestedFixedArrayLength.proved : ⊢ Solkey.Taclets.Memory.testMemoryNestedFixedArrayLength.problem := by sol_prove
theorem Solkey.Taclets.Memory.testMemoryDynamicArrayDefaultLength.proved : ⊢ Solkey.Taclets.Memory.testMemoryDynamicArrayDefaultLength.problem := by sol_prove
theorem Solkey.Taclets.Memory.testStorageToMemoryCopyComplexPath.proved : ⊢ Solkey.Taclets.Memory.testStorageToMemoryCopyComplexPath.problem := by sol_prove
theorem Solkey.Taclets.Memory.testStorageToMemoryCopyField.proved : ⊢ Solkey.Taclets.Memory.testStorageToMemoryCopyField.problem := by sol_prove
theorem Solkey.Taclets.Memory.testStorageToMemoryCopyRoot.proved : ⊢ Solkey.Taclets.Memory.testStorageToMemoryCopyRoot.problem := by sol_prove
theorem Solkey.Taclets.Memory.fixedArrayCopyFromMemory.proved : ⊢ Solkey.Taclets.Memory.fixedArrayCopyFromMemory.problem := by sol_prove
theorem Solkey.Taclets.Memory.storageArrayCopyShorterFromMemory.proved : ⊢ Solkey.Taclets.Memory.storageArrayCopyShorterFromMemory.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryStructArrayCopyShorterIntoLonger.proved : ⊢ Solkey.Taclets.Memory.memoryStructArrayCopyShorterIntoLonger.problem := by sol_prove
theorem Solkey.Taclets.Memory.storageArrayCopyToMemory.proved : ⊢ Solkey.Taclets.Memory.storageArrayCopyToMemory.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryDynamicArrayDeleteRebindsOnlyLocal.proved : ⊢ Solkey.Taclets.Memory.memoryDynamicArrayDeleteRebindsOnlyLocal.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryFixedArrayDeleteReadsZero.proved : ⊢ Solkey.Taclets.Memory.memoryFixedArrayDeleteReadsZero.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryNestedStructArrayElementDeleteReadsZero.proved : ⊢ Solkey.Taclets.Memory.memoryNestedStructArrayElementDeleteReadsZero.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryDeclDefault.proved : ⊢ Solkey.Taclets.Memory.memoryDeclDefault.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryArrayIndex.proved : ⊢ Solkey.Taclets.Memory.memoryArrayIndex.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryNewIntoStructField.proved : ⊢ Solkey.Taclets.Memory.memoryNewIntoStructField.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryNewIntoNestedField.proved : ⊢ Solkey.Taclets.Memory.memoryNewIntoNestedField.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryNewIntoIndex.proved : ⊢ Solkey.Taclets.Memory.memoryNewIntoIndex.problem := by sol_prove
theorem Solkey.Taclets.Memory.storageNewIntoField.proved : ⊢ Solkey.Taclets.Memory.storageNewIntoField.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryIndexWriteStorageRefRhsCapture.proved : ⊢ Solkey.Taclets.Memory.memoryIndexWriteStorageRefRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryIndexWriteStorageStructCopy.proved : ⊢ Solkey.Taclets.Memory.memoryIndexWriteStorageStructCopy.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryIndexWriteStorageRefOutOfBoundsReverts.proved : ⊢ Solkey.Taclets.Memory.memoryIndexWriteStorageRefOutOfBoundsReverts.problem := by sol_prove (steps := 128)
theorem Solkey.Taclets.Memory.memoryIndexWriteStorageRefSourceOutOfBoundsReverts.proved : ⊢ Solkey.Taclets.Memory.memoryIndexWriteStorageRefSourceOutOfBoundsReverts.problem := by sol_prove (steps := 128)
theorem Solkey.Taclets.Memory.memoryIndexWriteMemRefRhsCapture.proved : ⊢ Solkey.Taclets.Memory.memoryIndexWriteMemRefRhsCapture.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryIndexDeleteNonSimpleIndexCapture.proved : ⊢ Solkey.Taclets.Memory.memoryIndexDeleteNonSimpleIndexCapture.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryFieldSubAssignUnfold.proved : ⊢ Solkey.Taclets.Memory.memoryFieldSubAssignUnfold.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryFieldMulAssignUnfold.proved : ⊢ Solkey.Taclets.Memory.memoryFieldMulAssignUnfold.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryFieldDivAssignUnfold.proved : ⊢ Solkey.Taclets.Memory.memoryFieldDivAssignUnfold.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryFieldModAssignUnfold.proved : ⊢ Solkey.Taclets.Memory.memoryFieldModAssignUnfold.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryFieldPostincrementUnfold.proved : ⊢ Solkey.Taclets.Memory.memoryFieldPostincrementUnfold.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryFieldPredecrementUnfold.proved : ⊢ Solkey.Taclets.Memory.memoryFieldPredecrementUnfold.problem := by sol_prove
theorem Solkey.Taclets.Memory.memoryFieldPostdecrementUnfold.proved : ⊢ Solkey.Taclets.Memory.memoryFieldPostdecrementUnfold.problem := by sol_prove
