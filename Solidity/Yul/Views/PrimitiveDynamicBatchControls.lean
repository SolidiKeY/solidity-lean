import Solidity.Yul.Views.PrimitiveDynamicSequence

/-! Batches, no-op writes, hash inputs and whole masks over the mixed primitive fixture. -/
namespace Solidity.Yul.Views.Controls
open Generic

/-- A run of several requests ends in the state of the last plan. -/
theorem pc_actual_batch : runOwnership? packedStepFrame (pcLayout.inventory.traversal pcFixed)
    [(1,11),(2,2),(3,3)] pcSigned.step.1.2 pcSigned.step.2 =
      (some (.ok ()),pcBool.step.1.2,pcBool.step.2) := by
  rw [pcUnsigned.batch_nonstatic _ rfl,pcWord.batch_nonstatic _ rfl,pcBool.batch_nonstatic _ rfl]
  rfl

theorem pc_static_batch_stops : runOwnership? {packedStepFrame with static := true} (pcLayout.inventory.traversal pcFixed)
    [(1,11),(2,2),(3,3)] pcSigned.step.1.2 pcSigned.step.2 =
      (some (.error (.revert [])),pcSigned.step.1.2,pcSigned.step.2) :=
  (pcUnsigned.withStatic true).batch_static _ rfl

/-- A batch keeps every owner typing, whatever its requests are. -/
theorem pc_batch_MemOK (requests) (H : Source.HeapTy) (ok : Source.MemOK pcEnv H pcSigned.step.1.2) :
    Source.MemOK pcEnv H (runOwnership? packedStepFrame (pcLayout.inventory.traversal pcFixed)
      requests pcSigned.step.1.2 pcSigned.step.2).2.1 := runOwnership?_MemOK _ _ _ _ _ H ok

theorem pcunsigned_noop_ready : (pcUnsigned.following? rfl 1 11).isSome :=
  pcUnsigned.ready_at rfl pcunsigned_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcUnsignedNoop := (pcUnsigned.following? rfl 1 11).get pcunsigned_noop_ready

/-- Writing the word already there is still one journalled operation. -/
theorem pc_noop_still_journals :
    pcUnsignedNoop.after.source.journal.length = pcUnsigned.step.1.2.2.ex.journal.length + 1 := by
  unfold CheckedWrite.after
  rw [pcUnsignedNoop.nonstatic rfl]
  exact Source.ExecState.journal_apply _ pcUnsignedNoop.sourceOp

/-- The length read after a shrink to zero is the written word. -/
theorem pc_zero_length : (Source.readLen packedStepFrame (pcPath "ss")).run pcZero.step.1.2 = (.ok 0,pcZero.step.1.2) :=
  pcZero.header_readLen rfl pcSEntry rfl

/-- The whole residual map after the shrink to zero, not only selected bytes. -/
theorem pc_zero_mask (q : Roadmap.Word) : pcZero.step.2.cells (complementKey false account q) =
    packedMask (pcLayout.inventory.snapshot pcFixed pcZeroRaw) pcZeroRaw q := by
  have mask := congrFun (pcZero.complement rfl) q
  rw [pcZero.next_snapshot,pczero_next] at mask
  exact mask

/-- Live paths after regrowth are distinct across all element families. -/
theorem pc_paths_unique : ((pcLayout.inventory.snapshot pcFixed pcRegrowRaw).map ScalarPath.path).Nodup :=
  List.pairwise_map.mpr (((packedSeparationCheck_iff _).mp (by decide +kernel)).imp fun apart => apart.1)

theorem pc_real_signed_hash_input (i : Nat) : (pcS.element Roadmap.Evm.withKeccak account i).slot.val =
    (Roadmap.Evm.withKeccak.keccak (layoutPreimageBytes (.data (pcS.registration account).slot.val))+i/16)%(2^256) :=
  pcS.element_word Roadmap.Evm.withKeccak account i
theorem pc_real_packed_hash_input (i : Nat) : (pcU.element Roadmap.Evm.withKeccak account i).slot.val =
    (Roadmap.Evm.withKeccak.keccak (layoutPreimageBytes (.data (pcU.registration account).slot.val))+i/10)%(2^256) :=
  pcU.element_word Roadmap.Evm.withKeccak account i
theorem pc_real_bool_hash_input (i : Nat) : (pcB.element Roadmap.Evm.withKeccak account i).slot.val =
    (Roadmap.Evm.withKeccak.keccak (layoutPreimageBytes (.data (pcB.registration account).slot.val))+i/32)%(2^256) :=
  pcB.element_word Roadmap.Evm.withKeccak account i
theorem pc_real_bytes_hash_input (i : Nat) : (pcY.element Roadmap.Evm.withKeccak account i).slot.val =
    (Roadmap.Evm.withKeccak.keccak (layoutPreimageBytes (.data (pcY.registration account).slot.val))+i/10)%(2^256) :=
  pcY.element_word Roadmap.Evm.withKeccak account i
theorem pc_real_address_hash_input (i : Nat) : (pcZ.element Roadmap.Evm.withKeccak account i).slot.val =
    (Roadmap.Evm.withKeccak.keccak (layoutPreimageBytes (.data (pcZ.registration account).slot.val))+i/1)%(2^256) :=
  pcZ.element_word Roadmap.Evm.withKeccak account i

theorem pc_payload_sign_boundary : readIntPayload pcI16 32767 = 32767 ∧ readIntPayload pcI16 32768 = -32768 ∧
    readIntPayload pcI16 65535 = -1 ∧ intPayload pcI16 (-32768) = 32768 ∧ intPayload pcI16 (-1) = 65535 := by decide

theorem pc_wrong_root_type : pcEnv.rootTy (pcName "ss") ≠ some (.array .storage (.int pcU24) none) := by decide
theorem pc_wrong_index_shape : pcEnv.cellTy ⟨pcName "ss",[.field 0]⟩ = .tuple [] := rfl

end Solidity.Yul.Views.Controls
