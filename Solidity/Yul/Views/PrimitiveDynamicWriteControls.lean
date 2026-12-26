import Solidity.Yul.Views.PrimitiveDynamicFrameControls

namespace Solidity.Yul.Views.Controls

def pcBoolWriteWord : Roadmap.Word := (pcB.element pcFixed account 0).field.saveWord pcB0 ⟨1,by decide⟩
def pcSignedWriteWord : Roadmap.Word := (pcS.element pcFixed account 0).field.saveWord pcS0 ⟨32768,by decide⟩

def pcBoolZeroRaw := saveSlot pcRegrowRaw 3 0
theorem pcboolzero_ready : (pcRegrow.following? rfl 3 0).isSome :=
  pcRegrow.ready_at rfl pcregrow_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcBoolZero := (pcRegrow.following? rfl 3 0).get pcboolzero_ready
theorem pcboolzero_next : pcBoolZero.nextRaw = pcBoolZeroRaw := pcRegrow.following_raw_at rfl pcregrow_next pcBoolZero
theorem pcboolzero_map : finiteEncode pcBoolZero.next (pcBoolZero.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcBoolZero.step.2.cells (complementKey false account q)) = some pcBoolZeroRaw := pcBoolZero.reencode_at rfl pcboolzero_next

def pcBoolRegrowRaw := saveSlot pcBoolZeroRaw 3 3
theorem pcboolregrow_ready : (pcBoolZero.following? rfl 3 3).isSome :=
  pcBoolZero.ready_at rfl pcboolzero_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcBoolRegrow := (pcBoolZero.following? rfl 3 3).get pcboolregrow_ready
theorem pcboolregrow_next : pcBoolRegrow.nextRaw = pcBoolRegrowRaw := pcBoolZero.following_raw_at rfl pcboolzero_next pcBoolRegrow
theorem pcboolregrow_map : finiteEncode pcBoolRegrow.next (pcBoolRegrow.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcBoolRegrow.step.2.cells (complementKey false account q)) = some pcBoolRegrowRaw := pcBoolRegrow.reencode_at rfl pcboolregrow_next

def pcBoolWriteRaw := saveSlot pcBoolRegrowRaw 4000 pcBoolWriteWord
theorem pcboolwrite_ready : (pcBoolRegrow.following? rfl 4000 pcBoolWriteWord).isSome :=
  pcBoolRegrow.ready_at rfl pcboolregrow_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcBoolWrite := (pcBoolRegrow.following? rfl 4000 pcBoolWriteWord).get pcboolwrite_ready
theorem pcboolwrite_next : pcBoolWrite.nextRaw = pcBoolWriteRaw := pcBoolRegrow.following_raw_at rfl pcboolregrow_next pcBoolWrite
theorem pcboolwrite_map : finiteEncode pcBoolWrite.next (pcBoolWrite.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcBoolWrite.step.2.cells (complementKey false account q)) = some pcBoolWriteRaw := pcBoolWrite.reencode_at rfl pcboolwrite_next

def pcSignedWriteRaw := saveSlot pcBoolWriteRaw 1000 pcSignedWriteWord
theorem pcsignedwrite_ready : (pcBoolWrite.following? rfl 1000 pcSignedWriteWord).isSome :=
  pcBoolWrite.ready_at rfl pcboolwrite_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcSignedWrite := (pcBoolWrite.following? rfl 1000 pcSignedWriteWord).get pcsignedwrite_ready
theorem pcsignedwrite_next : pcSignedWrite.nextRaw = pcSignedWriteRaw := pcBoolWrite.following_raw_at rfl pcboolwrite_next pcSignedWrite
theorem pcsignedwrite_map : finiteEncode pcSignedWrite.next (pcSignedWrite.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcSignedWrite.step.2.cells (complementKey false account q)) = some pcSignedWriteRaw := pcSignedWrite.reencode_at rfl pcsignedwrite_next
theorem pc_written_integer_owned_read {p t cursor} (h : PathIntHeader pcEnv p t cursor) (i : Nat)
    (member : h.element pcFixed account i ∈ pcLayout.inventory.snapshot pcFixed pcSignedWriteRaw) :
    (Source.readLoc packedStepFrame (Source.Loc.stor (τ := .int t) (h.elementPath i))).run pcSignedWrite.step.1.2 =
      (.ok (h.element_type i ▸ h.elementValue pcFixed account i (pcSignedWriteRaw (h.element pcFixed account i).slot)),pcSignedWrite.step.1.2) :=
  h.read_owned pcSignedWrite rfl pcsignedwrite_next _ rfl i member

theorem pc_written_scalar_owned_read {p k cursor} (h : PathScalarHeader pcEnv p k cursor) (i : Nat)
    (member : h.element pcFixed account i ∈ pcLayout.inventory.snapshot pcFixed pcSignedWriteRaw)
    (v : Source.Val pcEnv.layout (pcEnv.cellTy (h.elementPath i)))
    (decoded : (h.element pcFixed account i).codec.decode
      ((h.element pcFixed account i).field.findWord (pcSignedWriteRaw (h.element pcFixed account i).slot)) = some v) :
    (Source.readLoc packedStepFrame (Source.Loc.stor (τ := k.ty) (h.elementPath i))).run pcSignedWrite.step.1.2 =
      (.ok (h.element_type i ▸ v),pcSignedWrite.step.1.2) :=
  h.read_owned pcSignedWrite rfl pcsignedwrite_next _ rfl i member v decoded

theorem pc_integer_changed :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .int pcI16) ⟨pcName "ss",[.index 0]⟩)).run pcSignedWrite.step.1.2 =
      (.ok (.int (-32768) (by decide)),pcSignedWrite.step.1.2) := pc_written_integer_owned_read pcS 0 (pc_integer_member pcSEntry pcS rfl _ 0 (by decide))

theorem pc_scalar_survives_integer_write :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .bool) ⟨pcName "bs",[.index 0]⟩)).run pcSignedWrite.step.1.2 =
      (.ok (.bool true),pcSignedWrite.step.1.2) := pc_written_scalar_owned_read pcB 0 (pc_scalar_member pcBEntry pcB rfl _ 0 (by decide)) (.bool true) rfl

theorem pc_unsigned_survives_cross_writes :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .int pcU24) ⟨pcName "us",[.index 10]⟩)).run pcSignedWrite.step.1.2 =
      (.ok (.int 77 (by decide)),pcSignedWrite.step.1.2) := pc_written_integer_owned_read pcU 10 (pc_integer_member pcUEntry pcU rfl _ 10 (by decide))

theorem pc_word_survives_cross_writes :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .int .u256) ⟨pcName "ws",[.index 0]⟩)).run pcSignedWrite.step.1.2 =
      (.ok (.int 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide)),pcSignedWrite.step.1.2) := pc_written_integer_owned_read pcW 0 (pc_integer_member pcWEntry pcW rfl _ 0 (by decide))

theorem pc_bytes_survives_cross_writes :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := pcBytes.ty) ⟨pcName "ys",[.index 0]⟩)).run pcSignedWrite.step.1.2 =
      (.ok (.fixedBytes [1,2,3] rfl),pcSignedWrite.step.1.2) := pc_written_scalar_owned_read pcY 0 (pc_scalar_member pcYEntry pcY rfl _ 0 (by decide)) (.fixedBytes [1,2,3] rfl) rfl

theorem pc_address_survives_cross_writes :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .address false) ⟨pcName "zs",[.index 0]⟩)).run pcSignedWrite.step.1.2 =
      (.ok (.address ⟨0x1234,by decide⟩),pcSignedWrite.step.1.2) := pc_written_scalar_owned_read pcZ 0 (pc_scalar_member pcZEntry pcZ rfl _ 0 (by decide)) (.address ⟨0x1234,by decide⟩) rfl

theorem pc_written_every_H (H : Source.HeapTy) (ok : Source.MemOK pcEnv H pcState) : Source.MemOK pcEnv H pcSignedWrite.step.1.2 :=
  pcSignedWrite.MemOK H (pcBoolWrite.MemOK H (pcBoolRegrow.MemOK H (pcBoolZero.MemOK H (pc_every_H H ok))))

theorem pc_written_MemOK : Source.MemOK pcEnv pcState.2.heap.ty pcSignedWrite.step.1.2 := pc_written_every_H _ pc_initial_MemOK

theorem pc_final_endTx : finiteEncode pcSignedWrite.next ((companionEndTx pcSignedWrite.after).source.world.accounts account).storage
    (fun q => (companionEndTx pcSignedWrite.after).residual.cells (complementKey false account q)) = some pcSignedWriteRaw :=
  (pcSignedWrite.endTx_reencode rfl).trans (congrArg some pcsignedwrite_next)

end Solidity.Yul.Views.Controls
