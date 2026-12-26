import Solidity.Yul.Views.PrimitiveDynamicControls

namespace Solidity.Yul.Views.Controls

def pcUnsignedRaw := saveSlot pcRawSigned 1 11
theorem pcunsigned_ready : (pcSigned.following? rfl 1 11).isSome :=
  pcSigned.ready_at rfl pc_signed_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcUnsigned := (pcSigned.following? rfl 1 11).get pcunsigned_ready
theorem pcunsigned_next : pcUnsigned.nextRaw = pcUnsignedRaw := pcSigned.following_raw_at rfl pc_signed_next pcUnsigned
theorem pcunsigned_map : finiteEncode pcUnsigned.next (pcUnsigned.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcUnsigned.step.2.cells (complementKey false account q)) = some pcUnsignedRaw := pcUnsigned.reencode_at rfl pcunsigned_next

def pcWordRaw := saveSlot pcUnsignedRaw 2 2
theorem pcword_ready : (pcUnsigned.following? rfl 2 2).isSome :=
  pcUnsigned.ready_at rfl pcunsigned_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcWord := (pcUnsigned.following? rfl 2 2).get pcword_ready
theorem pcword_next : pcWord.nextRaw = pcWordRaw := pcUnsigned.following_raw_at rfl pcunsigned_next pcWord
theorem pcword_map : finiteEncode pcWord.next (pcWord.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcWord.step.2.cells (complementKey false account q)) = some pcWordRaw := pcWord.reencode_at rfl pcword_next

def pcBoolRaw := saveSlot pcWordRaw 3 3
theorem pcbool_ready : (pcWord.following? rfl 3 3).isSome :=
  pcWord.ready_at rfl pcword_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcBool := (pcWord.following? rfl 3 3).get pcbool_ready
theorem pcbool_next : pcBool.nextRaw = pcBoolRaw := pcWord.following_raw_at rfl pcword_next pcBool
theorem pcbool_map : finiteEncode pcBool.next (pcBool.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcBool.step.2.cells (complementKey false account q)) = some pcBoolRaw := pcBool.reencode_at rfl pcbool_next

def pcBytesPlanRaw := saveSlot pcBoolRaw 4 3
theorem pcbytesplan_ready : (pcBool.following? rfl 4 3).isSome :=
  pcBool.ready_at rfl pcbool_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcBytesPlan := (pcBool.following? rfl 4 3).get pcbytesplan_ready
theorem pcbytesplan_next : pcBytesPlan.nextRaw = pcBytesPlanRaw := pcBool.following_raw_at rfl pcbool_next pcBytesPlan
theorem pcbytesplan_map : finiteEncode pcBytesPlan.next (pcBytesPlan.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcBytesPlan.step.2.cells (complementKey false account q)) = some pcBytesPlanRaw := pcBytesPlan.reencode_at rfl pcbytesplan_next

def pcAddressPlanRaw := saveSlot pcBytesPlanRaw 5 2
theorem pcaddressplan_ready : (pcBytesPlan.following? rfl 5 2).isSome :=
  pcBytesPlan.ready_at rfl pcbytesplan_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcAddressPlan := (pcBytesPlan.following? rfl 5 2).get pcaddressplan_ready
theorem pcaddressplan_next : pcAddressPlan.nextRaw = pcAddressPlanRaw := pcBytesPlan.following_raw_at rfl pcbytesplan_next pcAddressPlan
theorem pcaddressplan_map : finiteEncode pcAddressPlan.next (pcAddressPlan.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcAddressPlan.step.2.cells (complementKey false account q)) = some pcAddressPlanRaw := pcAddressPlan.reencode_at rfl pcaddressplan_next

def pcShrinkRaw := saveSlot pcAddressPlanRaw 0 1
theorem pcshrink_ready : (pcAddressPlan.following? rfl 0 1).isSome :=
  pcAddressPlan.ready_at rfl pcaddressplan_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcShrink := (pcAddressPlan.following? rfl 0 1).get pcshrink_ready
theorem pcshrink_next : pcShrink.nextRaw = pcShrinkRaw := pcAddressPlan.following_raw_at rfl pcaddressplan_next pcShrink
theorem pcshrink_map : finiteEncode pcShrink.next (pcShrink.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcShrink.step.2.cells (complementKey false account q)) = some pcShrinkRaw := pcShrink.reencode_at rfl pcshrink_next

def pcZeroRaw := saveSlot pcShrinkRaw 0 0
theorem pczero_ready : (pcShrink.following? rfl 0 0).isSome :=
  pcShrink.ready_at rfl pcshrink_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcZero := (pcShrink.following? rfl 0 0).get pczero_ready
theorem pczero_next : pcZero.nextRaw = pcZeroRaw := pcShrink.following_raw_at rfl pcshrink_next pcZero
theorem pczero_map : finiteEncode pcZero.next (pcZero.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcZero.step.2.cells (complementKey false account q)) = some pcZeroRaw := pcZero.reencode_at rfl pczero_next

def pcRegrowRaw := saveSlot pcZeroRaw 0 18
theorem pcregrow_ready : (pcZero.following? rfl 0 18).isSome :=
  pcZero.ready_at rfl pczero_next (by decide +kernel) (by decide +kernel)
@[irreducible]
def pcRegrow := (pcZero.following? rfl 0 18).get pcregrow_ready
theorem pcregrow_next : pcRegrow.nextRaw = pcRegrowRaw := pcZero.following_raw_at rfl pczero_next pcRegrow
theorem pcregrow_map : finiteEncode pcRegrow.next (pcRegrow.step.1.2.2.ex.world.accounts account).storage
    (fun q => pcRegrow.step.2.cells (complementKey false account q)) = some pcRegrowRaw := pcRegrow.reencode_at rfl pcregrow_next

end Solidity.Yul.Views.Controls
