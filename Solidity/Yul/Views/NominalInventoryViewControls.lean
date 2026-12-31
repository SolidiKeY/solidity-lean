import Solidity.Yul.Views.NominalInventoryPreparation
import Solidity.Yul.Views.NominalInventoryControls

namespace Solidity.Yul.Views.NominalInventory.Controls

def observe (m : ByteView) : Bool :=
  match InventoryDecoder.writeback decode NominalMemory.Controls.state NominalMemory.Controls.placement NominalMemory.Controls.placement .initial [entry] m with
  | some (.ok (),after) =>
    decide (NominalMemory.Controls.aliasRead after .here 0 = some ⟨2^256-32768,by decide⟩ ∧
      NominalMemory.Controls.aliasRead after (.there .here) 0 = some ⟨2^256-32768,by decide⟩ ∧
      NominalMemory.Controls.aliasRead after .here 1 = some 0 ∧ after.2.heap.next=1 ∧
      (m 212).toNat=165)
  | _ => false

/-- info: true -/
#guard_msgs in #eval observe NominalMemory.Controls.newRaw
/-- info: false -/
#guard_msgs in #eval observe NominalMemory.Controls.oldRaw
/-- info: false -/
#guard_msgs in #eval observe (mstore NominalMemory.Controls.newRaw 128 65535)
def reconstruction (m : ByteView) : Bool :=
  match InventoryDecoder.updates decode NominalMemory.Controls.placement NominalMemory.Controls.placement [entry] [entry] m with
  | some us => decide (readBytes (reencodeInventory us m) 0 256=readBytes m 0 256)
  | none => false
/-- info: true -/
#guard_msgs in #eval reconstruction NominalMemory.Controls.newRaw
/-- info: false -/
#guard_msgs in #eval reconstruction (mstore NominalMemory.Controls.newRaw 128 65535)

/-- An actual changed whole-source result for the additive inventory dispatcher. -/
theorem changed_source :
    InventoryDecoder.writeback codec.decode NominalMemory.Controls.state NominalMemory.Controls.placement
      NominalMemory.Controls.placement .initial [entry] NominalMemory.Controls.newRaw =
      some (.ok (),NominalMemory.Controls.newState) := by
  obtain ⟨o,prepared,data⟩ := Option.map_eq_some_iff.mp
    (snapshot_encode NominalMemory.Controls.placement NominalMemory.Controls.small (some 2) 2
      NominalMemory.Controls.lengthOK (by decide) NominalMemory.Controls.newValues
      NominalMemory.Controls.newRaw 128 (by rfl) (by trivial) rfl (by decide))
  have shape : o.shape = .array false 2 :=
    memoryShape_unique o.shaped (data.symm ▸ HasMemoryShape.array 2 NominalMemory.Controls.lengthOK
      (fun i => Source.Data.val (NominalMemory.Controls.newValues i)))
  have capacity : o.shape.size ≤ (NominalMemory.Controls.placement.shape entry.id).size := by
    rw [shape]
    decide
  have decoded : decode NominalMemory.Controls.placement [entry] entry.ty
      NominalMemory.Controls.newRaw (NominalMemory.Controls.placement.address entry.id)=some o := prepared
  rw [codec.writeback_single NominalMemory.Controls.state NominalMemory.Controls.placement NominalMemory.Controls.placement .initial entry
    NominalMemory.Controls.newRaw o (by with_reducible exact decoded) capacity,data]
  dsimp only [entry,NominalMemory.Controls.arrayTy]
  rw [memberArrayHeapPut_run NominalMemory.Controls.state 0 (.udvt NominalMemory.Controls.small)
    (some 2) 2 NominalMemory.Controls.lengthOK NominalMemory.Controls.newValues (by rfl)]
  rfl

/-- The new complete source result inhabits the actual owner invariant. -/
theorem changed_MemOK : Source.MemOK NominalMemory.Controls.env NominalMemory.Controls.heap.ty
    NominalMemory.Controls.newState :=
  codec.writeback_MemOK NominalMemory.Controls.heap.ty NominalMemory.Controls.state
    NominalMemory.Controls.placement NominalMemory.Controls.placement .initial [entry]
    NominalMemory.Controls.newRaw _ changed_source NominalMemory.Controls.actual_MemOK

end Solidity.Yul.Views.NominalInventory.Controls

/-! An inhabited changed-source result with constructed physical output view
and retained allocation history, using the existing canonical nominal fixture. -/
namespace Solidity.Yul.Views.NominalInventory.ViewControls
open Solidity.Yul.Views

theorem coverage : CoversMixedHeap [NominalInventory.Controls.entry] := by
  intro a present
  have bound : a<NominalMemory.Controls.heap.next := by
    apply Nat.lt_of_not_le
    intro high
    rw [NominalMemory.Controls.heap.bounded a high] at present
    cases present
  change a<1 at bound
  have zero : a=0 := by omega
  subst a
  exact ⟨NominalInventory.Controls.entry,List.mem_cons_self,rfl⟩

/-- Exact actual source output and every raw byte have the same realized heap.
The witness carries the constructed Placement and RetainedAllocation. -/
theorem changed_view : ∃ realized : InventoryRealization NominalMemory.Controls.placement,
    withSourceHeap NominalMemory.Controls.state realized.heap=NominalMemory.Controls.newState ∧
    CoversMixedHeap realized.entries ∧ (realized.entries.map MixedHeapEntry.id).Nodup ∧
    realized.heap.ty=NominalMemory.Controls.heap.ty ∧ realized.heap.next=1 ∧
    realized.placement.address=NominalMemory.Controls.placement.address ∧
    realized.placement.free=NominalMemory.Controls.placement.free ∧
    encodeMixedHeap realized.placement realized.entries NominalMemory.Controls.newRaw=
      NominalMemory.Controls.newRaw := by
  obtain ⟨realized,run,covered,distinct,types,next,addresses,free,raw⟩ :=
    codec.writeback_view NominalMemory.Controls.state NominalMemory.Controls.placement
      NominalMemory.Controls.placement .initial [NominalInventory.Controls.entry] coverage (by decide)
      NominalMemory.Controls.newRaw _ NominalInventory.Controls.changed_source
  exact ⟨realized,(congrArg Prod.snd run).symm,covered,distinct,types,next,addresses,free,raw⟩

theorem changed_owner : Source.MemOK NominalMemory.Controls.env NominalMemory.Controls.heap.ty
    NominalMemory.Controls.newState := NominalInventory.Controls.changed_MemOK

end Solidity.Yul.Views.NominalInventory.ViewControls
