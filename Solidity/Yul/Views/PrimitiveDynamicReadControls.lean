import Solidity.Yul.Views.PrimitiveDynamicSequence

namespace Solidity.Yul.Views.Controls

theorem pc_integer_member {p t cursor} (entry : {entry // entry ∈ pcLayout.headerTrace}) (h : PathIntHeader pcEnv p t cursor)
    (same : entry.val = (p,.integer t,cursor)) (m : SlotView) (i : Nat) (bound : i < (m (h.registration account).slot).val) :
    h.element pcFixed account i ∈ pcLayout.inventory.snapshot pcFixed m := by
  obtain ⟨_,inside⟩ := entry
  subst same
  exact pcLayout.live_member pcFixed m ⟨_,inside⟩ _ ((h.elements_member pcFixed account _ _).mpr ⟨i,bound,rfl⟩)

theorem pc_scalar_member {p k cursor} (entry : {entry // entry ∈ pcLayout.headerTrace}) (h : PathScalarHeader pcEnv p k cursor)
    (same : entry.val = (p,.scalar k,cursor)) (m : SlotView) (i : Nat) (bound : i < (m (h.registration account).slot).val) :
    h.element pcFixed account i ∈ pcLayout.inventory.snapshot pcFixed m := by
  obtain ⟨_,inside⟩ := entry
  subst same
  exact pcLayout.live_member pcFixed m ⟨_,inside⟩ _ ((h.elements_member pcFixed account _ _).mpr ⟨i,bound,rfl⟩)

theorem pc_integer_owned_read {p t cursor} (h : PathIntHeader pcEnv p t cursor) (i : Nat)
    (member : h.element pcFixed account i ∈ pcLayout.inventory.snapshot pcFixed pcRegrowRaw) :
    (Source.readLoc packedStepFrame (Source.Loc.stor (τ := .int t) (h.elementPath i))).run pcRegrow.step.1.2 =
      (.ok (h.element_type i ▸ h.elementValue pcFixed account i (pcRegrowRaw (h.element pcFixed account i).slot)),pcRegrow.step.1.2) :=
  h.read_owned pcRegrow rfl pcregrow_next _ rfl i member

theorem pc_scalar_owned_read {p k cursor} (h : PathScalarHeader pcEnv p k cursor) (i : Nat)
    (member : h.element pcFixed account i ∈ pcLayout.inventory.snapshot pcFixed pcRegrowRaw)
    (v : Source.Val pcEnv.layout (pcEnv.cellTy (h.elementPath i)))
    (decoded : (h.element pcFixed account i).codec.decode
      ((h.element pcFixed account i).field.findWord (pcRegrowRaw (h.element pcFixed account i).slot)) = some v) :
    (Source.readLoc packedStepFrame (Source.Loc.stor (τ := k.ty) (h.elementPath i))).run pcRegrow.step.1.2 =
      (.ok (h.element_type i ▸ v),pcRegrow.step.1.2) :=
  h.read_owned pcRegrow rfl pcregrow_next _ rfl i member v decoded

theorem pc_signed_negative :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .int pcI16) ⟨pcName "ss",[.index 0]⟩)).run pcRegrow.step.1.2 =
      (.ok (.int (-1) (by decide)),pcRegrow.step.1.2) := pc_integer_owned_read pcS 0 (pc_integer_member pcSEntry pcS rfl pcRegrowRaw 0 (by decide))

theorem pc_signed_tail77 :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .int pcI16) ⟨pcName "ss",[.index 16]⟩)).run pcRegrow.step.1.2 =
      (.ok (.int 77 (by decide)),pcRegrow.step.1.2) := pc_integer_owned_read pcS 16 (pc_integer_member pcSEntry pcS rfl pcRegrowRaw 16 (by decide))

theorem pc_signed_tail_min :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .int pcI16) ⟨pcName "ss",[.index 17]⟩)).run pcRegrow.step.1.2 =
      (.ok (.int (-32768) (by decide)),pcRegrow.step.1.2) := pc_integer_owned_read pcS 17 (pc_integer_member pcSEntry pcS rfl pcRegrowRaw 17 (by decide))

theorem pc_unsigned_other_family :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .int pcU24) ⟨pcName "us",[.index 10]⟩)).run pcRegrow.step.1.2 =
      (.ok (.int 77 (by decide)),pcRegrow.step.1.2) := pc_integer_owned_read pcU 10 (pc_integer_member pcUEntry pcU rfl pcRegrowRaw 10 (by decide))

theorem pc_full_word :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .int .u256) ⟨pcName "ws",[.index 0]⟩)).run pcRegrow.step.1.2 =
      (.ok (.int 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide)),pcRegrow.step.1.2) := pc_integer_owned_read pcW 0 (pc_integer_member pcWEntry pcW rfl pcRegrowRaw 0 (by decide))

theorem pc_bool_other_family :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .bool) ⟨pcName "bs",[.index 1]⟩)).run pcRegrow.step.1.2 =
      (.ok (.bool true),pcRegrow.step.1.2) := pc_scalar_owned_read pcB 1 (pc_scalar_member pcBEntry pcB rfl pcRegrowRaw 1 (by decide)) (.bool true) rfl

theorem pc_bytes_other_family :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := pcBytes.ty) ⟨pcName "ys",[.index 0]⟩)).run pcRegrow.step.1.2 =
      (.ok (.fixedBytes [1,2,3] rfl),pcRegrow.step.1.2) := pc_scalar_owned_read pcY 0 (pc_scalar_member pcYEntry pcY rfl pcRegrowRaw 0 (by decide)) (.fixedBytes [1,2,3] rfl) rfl

theorem pc_address_other_family :
    (Source.readLoc (E := pcEnv) packedStepFrame (Source.Loc.stor (τ := .address false) ⟨pcName "zs",[.index 0]⟩)).run pcRegrow.step.1.2 =
      (.ok (.address ⟨0x1234,by decide⟩),pcRegrow.step.1.2) := pc_scalar_owned_read pcZ 0 (pc_scalar_member pcZEntry pcZ rfl pcRegrowRaw 0 (by decide)) (.address ⟨0x1234,by decide⟩) rfl

end Solidity.Yul.Views.Controls
