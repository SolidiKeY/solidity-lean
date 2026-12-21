import Solidity.Taclets.Common.Settled
import Solidity.Taclets.EvaluationOrder.Derived1
import Solidity.Taclets.EvaluationOrder.Derived2

/-!
# solkey's `taclets/EvaluationOrder.sol`, settled

Every obligation of `Solkey.Taclets.EvaluationOrder.problems` is derived
(`Derived1.lean`, `Derived2.lean`), none refuted: the `EvaluationOrder` conjunct of
`Solidity.Goals.solkeyTacletsDerived`, chained in the order of `problems`.
-/

namespace Solidity.Taclets.EvaluationOrder

open Solidity

theorem settled : Settled Solkey.Taclets.EvaluationOrder.problems [] :=
  Settled.of_covered_nil <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testMemoryEvaluationOrder.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testMemoryIndexWriteImpureIndexPrimitiveRhs.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testMemoryIndexWriteImpureIndexRefRhs.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testMemoryToStorageIndexCopyImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testNestedIndexWriteImpureIndexPrimitiveRhs.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testNestedIndexReadImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testNestedIndexWriteImpureReceiverAndIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testNestedIndexReadImpureReceiverAndIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testStorageDeleteImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testStoragePushImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testCompoundAssignImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testMemoryFieldWriteImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testIndexWriteReceiverReadsMutatedVar.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testStorageIndexWriteImpureIndexPrimitiveRhs.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testStorageIndexWriteImpureIndexRefRhs.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testStorageEvaluationOrder.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.testShiftOperandEvaluation.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexWriteRefSourceImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageFieldWriteRefSourceImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageFieldWriteStorageRefImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageFieldWriteRootRefImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryFieldWriteMemRefImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexWriteRootRefImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexWriteStorageRefImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryToStorageIndexImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryIndexWriteMemRefImpureReceiver.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.additionLeftImpureRightReadFirst.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.additionRightImpure.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.additionBothOperandsImpure.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.subtractionLeftImpureRightReadFirst.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.lessThanLeftImpureRightReadFirst.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.indexWriteBothImpureStorageRef.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.indexWriteBothImpureMemToStorage.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.indexWriteBothImpureMemoryValue.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.indexWriteBothImpureMemRef.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryIndexWriteStorageRefImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexMappingPostincrementAssignmentIndexTarget.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexMappingPostdecrementAssignmentIndexTarget.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexArrayPostincrementAssignmentIndexTarget.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexArrayPostdecrementAssignmentIndexTarget.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryIndexArrayPostincrementAssignmentIndexTarget.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryIndexArrayPostdecrementAssignmentIndexTarget.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.localAssignPostincrementSelf.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.localAssignPostdecrementSelf.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.localAssignPostincrementOther.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexAddAssignStorageKey.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexSubAssignImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexMulAssignImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexDivAssignImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexModAssignImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.storageIndexAddAssignImpureReceiverAndIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryIndexAddAssignMemoryKey.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryIndexSubAssignImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryIndexMulAssignImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryIndexDivAssignImpureIndex.proved <|
    .cons_derived Solkey.Taclets.EvaluationOrder.memoryIndexModAssignImpureIndex.proved <|
    .nil

/--
info: 'Solidity.Taclets.EvaluationOrder.settled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms settled

end Solidity.Taclets.EvaluationOrder
