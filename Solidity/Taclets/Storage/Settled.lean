import Solidity.Taclets.Common.Settled
import Solidity.Taclets.Storage.Derived1
import Solidity.Taclets.Storage.Derived2
import Solidity.Taclets.Storage.Derived3
import Solidity.Taclets.Storage.DerivedSpec
import Solidity.Taclets.Remaining.StorageBitwise
import Solidity.Calculus.Closers

/-! Every obligation of `Solkey.Taclets.Storage.problems`, then the `ensures` of
`specArrayOfMappingsElement` and `specExistsWitnessBoundedByLength`, is derived; none is
refuted.  The chain follows the order of `problems`.  `settled` is the `Storage` conjunct of
`Solidity.Goals.solkeyTacletsDerived`.  `specExistsWitnessBoundedByLength` is proved here: its
leaf reads the length a push leaves, for which the closer has no clause. -/

namespace Solidity.Taclets.Storage

open Solidity
open scoped Scoped

/-- After a push the array has an element. -/
theorem push_len_pos {C : Contract} {E : Ty} {st st' : Storage C} {r : SRef C (.ref (.array E))}
    {val : SVal E → Option (SVal E)} (h : st.push r val = some st') :
    ∃ l : PrimTy.uint.Denote, st'.len r = some l ∧ 0 < l.val := by
  simp only [Storage.push, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, _, x, _, h⟩ := h
  split at h
  · refine ⟨_, by rw [Storage.len, Storage.find_save_same h]; rfl, ?_⟩
    simp only [SVal.view_array, lenU, List.length_append, List.length_singleton]
    omega
  · cases h

/-- `boolFlags.push(true);` ensures `\exists uint i; i + 1 == boolFlags.length`:
the witness is the new length less one. -/
theorem specExistsWitnessBoundedByLength :
    ⊢ spec[Solkey.Taclets.Storage]{specExistsWitnessBoundedByLength} := by
  sol_derive
  sol_leaf
  sol_close_unwrap
  intro σ
  sol_close_eval
  sol_close_saturate
  refine fun _ => .inl fun st' h _ _ _ hall => ?_
  obtain ⟨l, hl, hpos⟩ := push_len_pos h
  have hb : l.val < 2 ^ 256 := by have := l.property; simp [PrimTy.inRange] at this; omega
  exact hall (l.val - 1) (by omega) (by omega) (fun _ _ => ⟨l, hl, by omega⟩)
    (fun h => h (by omega) (by omega))

theorem settled : Settled (Solkey.Taclets.Storage.problems ++
      [spec[Solkey.Taclets.Storage]{specArrayOfMappingsElement},
       spec[Solkey.Taclets.Storage]{specExistsWitnessBoundedByLength}]) [] :=
  Settled.of_covered_nil <|
    .cons_derived Solkey.Taclets.Storage.storageAssignmentValueNested.proved <|
    .cons_derived Solkey.Taclets.Storage.storageAliasRebindAlias.proved <|
    .cons_derived Solkey.Taclets.Storage.storageDeepFieldPostincrement.proved <|
    .cons_derived Solkey.Taclets.Storage.storageDeepFieldPreincrement.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldAddAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldCopyStruct.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldCopyValueField.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDeepDivAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDeepModAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDeepMulAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDeepSubAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDeepWriteRead.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDelete.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDeleteThenCopy.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDeleteThenCopyDeep.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDivAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldModAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldMulAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPostdecrementAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPostdecrement.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPostincrementAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPostincrement.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPredecrementAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPredecrement.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPreincrementAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPreincrement.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldReadBindLocal.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldReadStoreRoot.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldSubAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldWriteCaptureSrc.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldWriteRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Storage.storageLocalDeclSkip.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootAddAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootCopySource.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootCopyStruct.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootDeleteStruct.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootDeleteThenCopy.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootDelete.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootDisjoint.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootDivAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootModAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootMulAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootMultipleWrites.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootPostdecrementAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootPostincrementAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootPostincrement.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootPredecrement.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootPreincrementAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootPreincrement.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootSubAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootWriteRhsCapture.proved <|
    .cons_derived Solkey.Taclets.Storage.testDeleteLocalValue.proved <|
    .cons_derived Solkey.Taclets.Storage.testNestedStorageWrites.proved <|
    .cons_derived Solkey.Taclets.Storage.testStorageAliases.proved <|
    .cons_derived Solkey.Taclets.Storage.testStorageDeletePaperCase.proved <|
    .cons_derived Solkey.Taclets.Storage.testStorageFieldDeepCopy.proved <|
    .cons_derived Solkey.Taclets.Storage.testStorageMapReadWriteAndDelete.proved <|
    .cons_derived Solkey.Taclets.Storage.testStorageMapStructCopy.proved <|
    .cons_derived Solkey.Taclets.Storage.testDeleteKeepsMappingElementEntries.proved <|
    .cons_derived Solkey.Taclets.Storage.testStorageRootDeepCopy.proved <|
    .cons_derived Solkey.Taclets.Storage.testStorageStructDeleteSkipsMappingMember.proved <|
    .cons_derived Solkey.Taclets.Storage.testStorageWriteAndRead.proved <|
    .cons_derived Solkey.Taclets.Storage.storageShorterStaticCopyClearsTail.proved <|
    .cons_derived Solkey.Taclets.Storage.testShiftRightNegativeRoundsDown.proved <|
    .cons_derived Solkey.Taclets.Storage.testShiftLeftFitsUint8.proved <|
    .cons_derived Solkey.Taclets.Storage.testShiftNonSimpleLeftOperand.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootReadWrite.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldWriteRead.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDeepAddAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldGlobalAge.proved <|
    .cons_derived Solkey.Taclets.Storage.storageAliasWrite.proved <|
    .cons_derived Solkey.Taclets.Storage.storageBoolRootReadWrite.proved <|
    .cons_derived Solkey.Taclets.Storage.storageBoolRootCopy.proved <|
    .cons_derived Solkey.Taclets.Storage.storageBoolFieldRead.proved <|
    .cons_derived Solkey.Taclets.Storage.storageBoolMappingRead.proved <|
    .cons_derived Solkey.Taclets.Storage.storageBoolArrayRead.proved <|
    .cons_derived Solkey.Taclets.Storage.storageBoolFieldStoreRoot.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFixedLengthStoreRoot.proved <|
    .cons_derived Solkey.Taclets.Storage.testCopyRootKeepsValueMembers.proved <|
    .cons_derived Solkey.Taclets.Storage.testCopyFieldNested.proved <|
    .cons_derived Solkey.Taclets.Storage.testCopyOfCopy.proved <|
    .cons_derived Solkey.Taclets.Storage.testCopyIntoMappingEntry.proved <|
    .cons_derived Solkey.Taclets.Storage.testCopyArrayMemberElements.proved <|
    .cons_derived Solkey.Taclets.Storage.testCopyPrimitiveRoot.proved <|
    .cons_derived Solkey.Taclets.Storage.testCopyStoreRootFromField.proved <|
    .cons_derived Solkey.Taclets.Storage.testCopyStoreRootFromIndex.proved <|
    .cons_derived Solkey.Taclets.Storage.testPushCopyThenDeleteTarget.proved <|
    .cons_derived Solkey.Taclets.Storage.nestedMappingWriteRead.proved <|
    .cons_derived Solkey.Taclets.Storage.nestedMappingRowAlias.proved <|
    .cons_derived Solkey.Taclets.Storage.arrayOfMappingsIndex.proved <|
    .cons_derived Solkey.Taclets.Storage.mappingOfLedgerMember.proved <|
    .cons_derived Solkey.Taclets.Storage.mappingPointerTernary.proved <|
    .cons_derived Solkey.Taclets.Storage.mappingReadAsKey.proved <|
    .cons_derived Solkey.Taclets.Storage.memoryFieldAsMappingKey.proved <|
    .cons_derived Solkey.Taclets.Storage.mappingEntryThroughMemoryToMappingEntry.proved <|
    .cons_derived Solkey.Taclets.Storage.boolKeyMapping.proved <|
    .cons_derived Solkey.Taclets.Storage.boolIsTrueOrFalse.proved <|
    .cons_derived Solkey.Taclets.Storage.boolKeyMappingSymbolicKey.proved <|
    .cons_derived Solkey.Taclets.Storage.storageSignedDivModAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldWriteCallReceiver.proved <|
    .cons_derived Solkey.Taclets.Storage.shiftStorageOperands.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldDeleteUnfold.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPredecrementUnfold.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPostdecrementUnfold.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootPostdecrement.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootPredecrementAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPreincrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPostincrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPredecrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldPostdecrementAssignmentUnfold.proved <|
    .cons_derived Solkey.Taclets.Storage.storageDeleteBoolKeyStruct.proved <|
    .cons_derived Solkey.Taclets.Storage.storageDeleteBoolKeyArray.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootBitwiseAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldBitwiseAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageIndexBitwiseAssign.proved <|
    .cons_derived Solkey.Taclets.Storage.storageRootCompoundValues.proved <|
    .cons_derived Solkey.Taclets.Storage.storageFieldCompoundValues.proved <|
    .cons_derived Solkey.Taclets.Storage.storageIndexCompoundValues.proved <|
    .cons_derived specArrayOfMappingsElement <|
    .cons_derived specExistsWitnessBoundedByLength <|
    .nil

/--
info: 'Solidity.Taclets.Storage.settled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms settled

end Solidity.Taclets.Storage
