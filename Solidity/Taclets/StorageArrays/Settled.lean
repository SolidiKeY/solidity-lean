import Solidity.Taclets.Common.Settled
import Solidity.Taclets.StorageArrays.Derived1
import Solidity.Taclets.StorageArrays.Derived2
import Solidity.Taclets.StorageArrays.Derived3
import Solidity.Taclets.StorageArrays.Derived4
import Solidity.Taclets.StorageArrays.Derived5
import Solidity.Taclets.StorageArrays.DerivedSlow
import Solidity.Taclets.Remaining.StorageArrayPushes
import Solidity.Taclets.Remaining.ComposedCallReceiver

/-! Every obligation of `Solkey.Taclets.StorageArrays.problems`, then the `ensures` of
`specFixedArrayOfMappingsElement`, is derived once five whole-array copies are: they are
the hypotheses of `settled_of`, whose conclusion is the `StorageArrays` conjunct of
`Solidity.Goals.solkeyTacletsDerived`.  The chain follows the order of `problems`. -/

namespace Solidity.Taclets.StorageArrays

open Solidity
open scoped Scoped

/-- The first 60 obligations. -/
theorem covered_first : Covered (Solkey.Taclets.StorageArrays.problems.take 60) [] :=
  .cons_derived Solkey.Taclets.StorageArrays.storageAssignmentValueIndexOnce.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageAssignmentValueRhsBeforeIndex.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.logicalAndStorageAssignmentSkipsIndex.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.logicalOrStorageAssignmentSkipsIndex.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexCopyValue.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexCopysourceAfterPush.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexDecomposeAfterPush.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexDeleteMappingBool.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexDeleteMappingStruct.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexDeleteNseIndex.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexDelete.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexDivAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexModAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMulAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMultipleWrites.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPostdecrementAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPostdecrement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPostincrementAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPostincrement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPredecrementAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPredecrement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPreincrementAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPreincrement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexReadMappingStoreRoot.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexReadNseIndex.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexSubAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexWriteNseChain.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageMatrixNseIndex.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageMatrixWriteRead.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePopAfterPush.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePopNonempty.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePopUnknownLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushEmpty.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushLengthPositive.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushLocalBind.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushNonsimpleArg.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushReadBack.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushReturnAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushReturnPrimitiveBind.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testDeepPopDoesNotResetMappingMember.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testDeleteArrayDoesNotResetElementMappingMember.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStorageArrayReadWrite.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStorageComplexReceiverPushFieldLvalue.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStorageComplexReceiverPushLvalueCopy.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStorageNestedPushReturnAlias.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStoragePushFieldLvalue.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStoragePushLvalueCopiesStorageSource.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStoragePushLvaluePrimitive.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStoragePushReturnAlias.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testArrayCopyClearsOldElements.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStorageIndexDeleteOutOfBoundsReverts.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedArrayDeleteKeepsLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedArrayLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedArrayIndexInBounds.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedStructArrayLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStructFixedMemberLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedElementOfDynamicArrayLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testNewArrayOfFixedElementLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testMappingOfFixedArrayLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedStructArrayDeleteResetsElements.proved <|
  .nil

/-- Obligations 61 to 120. -/
theorem covered_middle
    (mappingArrayCopyLongerIntoShorter :
      ⊢ Solkey.Taclets.StorageArrays.mappingArrayCopyLongerIntoShorter.problem)
    (mappingArrayCopyShorterIntoLonger :
      ⊢ Solkey.Taclets.StorageArrays.mappingArrayCopyShorterIntoLonger.problem)
    (fixedRowsCopyShorterIntoLonger : ⊢ Solkey.Taclets.StorageArrays.fixedRowsCopyShorterIntoLonger.problem)
    (structArrayCopyShorterIntoLonger : ⊢ Solkey.Taclets.StorageArrays.structArrayCopyShorterIntoLonger.problem)
    (basketArrayElementCopyShorterIntoLonger :
      ⊢ Solkey.Taclets.StorageArrays.basketArrayElementCopyShorterIntoLonger.problem) :
    Covered ((Solkey.Taclets.StorageArrays.problems.drop 60).take 60) [] :=
  .cons_derived Solkey.Taclets.StorageArrays.testStructWithFixedArrayDeleteKeepsLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testStructWithFixedArrayCopy.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedMappingArrayDeleteKeepsEntries.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testPopKeepsMappingElementEntries.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testPushBindMappingElement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageStaticToDynamicCopyKeepsLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedArrayOfFixedArraysLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testPopPushValueResetsValue.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testShorterCopyThenEmptyPushClearsTail.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testPushMappingOfFixedArrayPreservesEntries.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testDeleteEntryOfMappingInArrayKeepsOtherKeys.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testDeleteArrayOfMappingsOfFixedArraysKeepsEntries.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testShapeCopyFixedTailAndSourceIndependence.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testShapeCopyDynamicShrinkClearsReusedSlot.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testShapeCopyNestedSelfAliasPreservesValues.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedArrayOfMappingsOfFixedArraysLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testDynamicArrayOfMappingsOfFixedArraysLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testPushIndexedPrimitiveSourceOnce.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testPushIndexedFixedArraySourceOnce.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedShapePopPushResetsFixedElement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedShapeDeleteFixedElementKeepsLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedShapeDeleteDynamicThenPushFixedElement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testFixedShapeFixedElementStorageAlias.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testDeleteArrayLeavesDataPastLength.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testDanglingReferenceSurvivesPush.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testArrayCopyKeepsDestinationTail.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.testDanglingInnerArrayReappearsAfterPush.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageArrayCopyLongerIntoShorter.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageArrayPopPushFreshElement.proved <|
  .cons_derived mappingArrayCopyLongerIntoShorter <|
  .cons_derived mappingArrayCopyShorterIntoLonger <|
  .cons_derived Solkey.Taclets.StorageArrays.mappingArrayPopPushFreshElement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.fixedRowsCopyLongerIntoShorter.proved <|
  .cons_derived fixedRowsCopyShorterIntoLonger <|
  .cons_derived Solkey.Taclets.StorageArrays.fixedRowsPopPushFreshRow.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.listTripleCopyResizesRows.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.listTriplePopPushFreshElement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageBoolArrayPopPushFreshElement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageSignedArrayCopyShorterIntoLonger.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.structArrayFieldCopyLongerIntoShorter.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.structArrayFieldCopyShorterIntoLonger.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.structArrayCopyLongerIntoShorter.proved <|
  .cons_derived structArrayCopyShorterIntoLonger <|
  .cons_derived Solkey.Taclets.StorageArrays.structArrayPopPushFreshElement.proved <|
  .cons_derived basketArrayElementCopyShorterIntoLonger <|
  .cons_derived Solkey.Taclets.StorageArrays.structArrayFieldDeleteThenPushReadsZero.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.mappingStructArrayFieldDeleteThenPushReadsZero.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.structArrayDeleteThenPushReadsZero.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.structArrayElementDeleteReadsZero.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.structArrayMemberDeleteThenPushReadsZero.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.structArrayMemberCopyShorterIntoLonger.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.mappingStructArrayPopDeletePushReadsZero.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.fixedStructArrayCopyShorterIntoLonger.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.fixedStructArrayElementDeleteReadsZero.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexRootMapping.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexAddAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingAddAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexArrayAddAssignOutOfBoundsReverts.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexArrayReadOutOfBoundsReverts.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexReadComplexReceiverBindLocalRoot.proved <|
  .nil

/-- The obligations after the first 120. -/
theorem covered_last : Covered ((Solkey.Taclets.StorageArrays.problems.drop 60).drop 60) [] :=
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexWriteComplexReceiverCopySource.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageFieldWriteRootRhsComplexReceiver.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexWriteRootRhsComplexReceiver.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushValue.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushComplexReceiverNonsimpleArg.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushValueCopySource.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushMemoryCopySource.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushMemoryStructCopySource.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushReturnPrimitiveBindComplexReceiver.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushCompoundTarget.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushDivModTarget.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushIncrementTarget.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushCompoundSigned.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexWriteCallReceiver.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushPopCallReceiver.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageArrayMethodReferences.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComplexReceiver.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComposedCallReceiver.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageArrayMethodReferencesCallReceiver.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePopReferenceOutOfBounds.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePopReferenceCallOutOfBounds.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.newArrayCaptureStorageRoot.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.indexWriteValueRhsCapture.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexAddAssignUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexSubAssignUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMulAssignUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexDivAssignUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexModAssignUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPreincrementUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPostincrementUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPredecrementUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPostdecrementUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingSubAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingMulAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingDivAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingModAssign.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingPreincrement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingPostincrement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingPredecrement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingPostdecrement.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingPreincrementAssignment.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingPostincrementAssignment.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingPredecrementAssignment.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexMappingPostdecrementAssignment.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexReadArrayStoreRoot.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePopUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPreincrementAssignmentUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPostincrementAssignmentUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPredecrementAssignmentUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexPostdecrementAssignmentUnfold.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexReadMappingStoreRootStaticToDynamic.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexReadArrayStoreRootStaticToDynamic.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageDeletedFixedRowCopy.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageDeletedFixedByKeyCopy.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageDeletedDynamicRowCopy.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageDeletedStructWithFixedCopy.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageFieldWriteCopySourcePrim.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexWriteMappingCopySourcePrim.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storageIndexWriteArrayCopySourcePrim.proved <|
  .cons_derived Solkey.Taclets.StorageArrays.storagePushValueCopySourcePrim.proved <|
  .nil

theorem settled_of
    (mappingArrayCopyLongerIntoShorter :
      ⊢ Solkey.Taclets.StorageArrays.mappingArrayCopyLongerIntoShorter.problem)
    (mappingArrayCopyShorterIntoLonger :
      ⊢ Solkey.Taclets.StorageArrays.mappingArrayCopyShorterIntoLonger.problem)
    (fixedRowsCopyShorterIntoLonger : ⊢ Solkey.Taclets.StorageArrays.fixedRowsCopyShorterIntoLonger.problem)
    (structArrayCopyShorterIntoLonger : ⊢ Solkey.Taclets.StorageArrays.structArrayCopyShorterIntoLonger.problem)
    (basketArrayElementCopyShorterIntoLonger :
      ⊢ Solkey.Taclets.StorageArrays.basketArrayElementCopyShorterIntoLonger.problem) :
    Settled (Solkey.Taclets.StorageArrays.problems ++
      [spec[Solkey.Taclets.StorageArrays]{specFixedArrayOfMappingsElement}]) [] := by
  refine Settled.of_covered_nil (.append ?_
    (.cons_derived Solkey.Taclets.StorageArrays.specFixedArrayOfMappingsElement.proved .nil))
  rw [← List.take_append_drop 60 Solkey.Taclets.StorageArrays.problems,
    ← List.take_append_drop 60 (Solkey.Taclets.StorageArrays.problems.drop 60)]
  exact .append covered_first (.append
    (covered_middle mappingArrayCopyLongerIntoShorter mappingArrayCopyShorterIntoLonger
      fixedRowsCopyShorterIntoLonger structArrayCopyShorterIntoLonger
      basketArrayElementCopyShorterIntoLonger)
    covered_last)

/--
info: 'Solidity.Taclets.StorageArrays.settled_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms settled_of

end Solidity.Taclets.StorageArrays
