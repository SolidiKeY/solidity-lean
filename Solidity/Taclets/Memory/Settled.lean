import Solidity.Taclets.Common.Settled
import Solidity.Taclets.Memory.Derived1
import Solidity.Taclets.Memory.Derived2
import Solidity.Taclets.Memory.Derived3
import Solidity.Taclets.Memory.Derived4
import Solidity.Taclets.Memory.Refuted
import Solidity.Taclets.Remaining.MemoryPending

/-! Every obligation of `Solkey.Taclets.Memory.problems` is derived
(`Derived1.lean` to `Derived4.lean`, `Remaining/MemoryPending.lean`), except
`newArrayLengthUnfold` and `newArrayLengthUnfoldField`, which are refuted
(`Refuted.lean`); the chain follows the order of `problems`.  This is the `Memory`
conjunct of `Solidity.Goals.solkeyTacletsDerived` once its refuted list holds
these two, in this order. -/

namespace Solidity.Taclets.Memory

open Solidity

theorem settled : Settled Solkey.Taclets.Memory.problems
    [Solkey.Taclets.Memory.newArrayLengthUnfold.problem,
     Solkey.Taclets.Memory.newArrayLengthUnfoldField.problem] :=
  Settled.of_covered
    (fun _ h => by cases h with
      | head => exact Solkey.Taclets.Memory.newArrayLengthUnfold.refuted
      | tail _ h => cases h with
        | head => exact Solkey.Taclets.Memory.newArrayLengthUnfoldField.refuted
        | tail _ h => nomatch h) <|
    .cons_derived Solkey.Taclets.Memory.memoryWriteFromStoragePath.proved <|
    .cons_derived Solkey.Taclets.Memory.storagePushMemoryPathArgument.proved <|
    .cons_derived Solkey.Taclets.Memory.storagePushMemoryValueArgument.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryDeepField.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldAddAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldSubAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldMulAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldDivAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldModAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldAddAssignUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldAddAssignNse.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPreincrement.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPostincrement.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPredecrement.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPostdecrement.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPreincrementAssignment.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPostincrementAssignment.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPredecrementAssignment.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPostdecrementAssignment.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPreincrementUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldAlias.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldReferenceAssign.proved <|
    .cons_refuted (.head _) <|
    .cons_refuted (.tail _ (.head _)) <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayAddAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArraySubAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayMulAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayDivAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayModAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayAddAssignUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPreincrementUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPreincrement.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPostdecrement.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPostincrementAssignment.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPredecrementAssignment.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexWriteNse.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryRootAlias.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryRootDeleteFresh.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryStructArrayIndex.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryToStorage.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryToStorageIndexMappingCopyRootExample.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryToStorageIndexArrayCopyRootExample.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryToStorageIndexArrayCopyRootOutOfBoundsReverts.proved <|
    .cons_derived Solkey.Taclets.Memory.storageToMemory.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryAliasing.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryDeleteAlias.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryDeleteIdentityFieldFreshensSlot.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryDeletePrimitiveField.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryFieldShallowCopy.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryRootAlias.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryRootDeleteRebindsOnlyLocal.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryToStorageCopyComplexSource.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryToStorageCopyComplexTarget.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryToStorageCopyField.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryToStorageCopyRoot.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryTokenArrayAuxiliaryCases.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryUintArrayAuxiliaryCases.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryUintArrayPostdecrement.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryUintArrayPostincrement.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryUintArrayPredecrement.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryStructFixedMemberLength.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryFixedArrayLength.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryNestedFixedArrayLength.proved <|
    .cons_derived Solkey.Taclets.Memory.testMemoryDynamicArrayDefaultLength.proved <|
    .cons_derived Solkey.Taclets.Memory.testStorageToMemoryCopyComplexPath.proved <|
    .cons_derived Solkey.Taclets.Memory.testStorageToMemoryCopyField.proved <|
    .cons_derived Solkey.Taclets.Memory.testStorageToMemoryCopyRoot.proved <|
    .cons_derived Solkey.Taclets.Memory.fixedArrayCopyFromMemory.proved <|
    .cons_derived Solkey.Taclets.Memory.storageArrayCopyShorterFromMemory.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryStructArrayCopyShorterIntoLonger.proved <|
    .cons_derived Solkey.Taclets.Memory.storageArrayCopyToMemory.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryDynamicArrayDeleteRebindsOnlyLocal.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFixedArrayDeleteReadsZero.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryNestedStructArrayElementDeleteReadsZero.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryDeclDefault.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryArrayIndex.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryNewIntoStructField.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryNewIntoNestedField.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryNewIntoIndex.proved <|
    .cons_derived Solkey.Taclets.Memory.storageNewIntoField.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexWriteStorageRefRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexWriteStorageStructCopy.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexWriteStorageRefOutOfBoundsReverts.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexWriteStorageRefSourceOutOfBoundsReverts.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexWriteMemRefRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexDeleteNonSimpleIndexCapture.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldSubAssignUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldMulAssignUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldDivAssignUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldModAssignUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPostincrementUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPredecrementUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPostdecrementUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldDeleteUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldReadUnfoldResult.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexReadUnfoldResult.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArraySubAssignUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayMulAssignUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayDivAssignUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayModAssignUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPostincrementUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPredecrementUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPostdecrementUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayDeleteUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPostincrement.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPredecrement.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPreincrementAssignment.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexArrayPostdecrementAssignment.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPreincrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPostincrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPredecrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldPostdecrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexPreincrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexPostincrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexPredecrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexPostdecrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryFieldRead_unfold_rightSndRootResult.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryIndexRead_unfold_rightSndRootResult.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryBitwiseAssign.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryCallResultIndex.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryElementToStorageRoot.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryElementToStorageField.proved <|
    .cons_derived Solkey.Taclets.Memory.memoryElementToStorageIndex.proved <|
    .nil

/--
info: 'Solidity.Taclets.Memory.settled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms settled

end Solidity.Taclets.Memory
