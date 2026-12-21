import Solidity.Backend.MemoryOps.PhysicalFrameImage
import Solidity.Yul.Views.Bytes

/-! Bounded byte operations on the EXISTING typed invocation-frame image.
Capacity/physical Word fit/Source adequacy are distinct obligations. This module
adds operations, not a second source state or a target MCOPY interpreter. -/
namespace Solidity.Yul.Adapters.P6ByteMemory
open Solidity.Backend Solidity.Backend.MemoryOps.Physical Solidity.Evm.TryByteImage
variable {C : Contract} {Γ : Ctx}

/-- Record a nonempty accessed span, with the actual rounded high-water mark.
Empty spans neither validate their offset nor change accounting. -/
def touch (μ : FrameMem C Γ) (s : ByteSpan μ.capacity) : FrameMem C Γ :=
  if empty : s.length.val.toNat=0 then μ else
  {μ with
    highWaterWords:=max μ.highWaterWords ((s.offset.val.toNat+s.length.val.toNat+31)/32)
    resident:=by
      have bound : s.offset.val.toNat+s.length.val.toNat≤μ.capacity := s.fits.resolve_left empty
      rcases μ.aligned with ⟨k,hk⟩
      have old:=μ.resident
      omega
    zeroAbove:=by
      intro i high
      apply μ.zeroAbove i
      omega}


theorem touch_image (μ : FrameMem C Γ) (s : ByteSpan μ.capacity) : frameBytes (touch μ s)=frameBytes μ := by
  unfold touch
  split <;> rfl


def writeSpan (μ : FrameMem C Γ) (s : ByteSpan μ.capacity) (bytes : List UInt8)
    (length : bytes.length=s.length.val.toNat) : FrameMem C Γ :=
  if empty : s.length.val.toNat=0 then μ else
  {μ with
    data:=fun i=>if inside : s.offset.val.toNat≤i.val ∧ i.val<s.offset.val.toNat+s.length.val.toNat
      then bytes[i.val-s.offset.val.toNat]'(by omega) else μ.data i
    highWaterWords:=max μ.highWaterWords ((s.offset.val.toNat+s.length.val.toNat+31)/32)
    resident:=by
      have bound : s.offset.val.toNat+s.length.val.toNat≤μ.capacity := s.fits.resolve_left empty
      rcases μ.aligned with ⟨k,hk⟩
      have old:=μ.resident
      omega
    zeroAbove:=by
      intro i high
      have outside : ¬(s.offset.val.toNat≤i.val ∧ i.val<s.offset.val.toNat+s.length.val.toNat) := by omega
      rw [dif_neg outside]
      apply μ.zeroAbove i
      omega}


theorem write_empty (μ : FrameMem C Γ) (s : ByteSpan μ.capacity) (bytes : List UInt8) (length)
    (empty : s.length.val.toNat=0) : writeSpan μ s bytes length=μ := dif_pos empty

/-- Complete physical byte equality, not just a selected projection. -/
theorem write_image (μ : FrameMem C Γ) (s : ByteSpan μ.capacity) (bytes : List UInt8) (length) :
    frameBytes (writeSpan μ s bytes length)=
      Environment.writeBytes (frameBytes μ) s.offset.val.toNat bytes := by
  by_cases empty : s.length.val.toNat=0
  · have nil : bytes=[] := List.eq_nil_iff_length_eq_zero.mpr (length.trans empty)
    rw [write_empty μ s bytes length empty,nil]
    rfl
  · have bound : s.offset.val.toNat+s.length.val.toNat≤μ.capacity := s.fits.resolve_left empty
    funext k
    unfold writeSpan
    rw [dif_neg empty]
    change (if h : k<μ.capacity then _ else 0)=_
    by_cases hk : k<μ.capacity
    · rw [dif_pos hk]
      dsimp only
      by_cases inside : s.offset.val.toNat≤k ∧ k<s.offset.val.toNat+s.length.val.toNat
      · rw [dif_pos inside]
        have add : s.offset.val.toNat+(k-s.offset.val.toNat)=k := by omega
        simpa only [add] using (Environment.writeBytes_at bytes s.offset.val.toNat
          (k-s.offset.val.toNat) (frameBytes μ) (by omega)).symm
      · rw [dif_neg inside,Environment.writeBytes_frame _ _ _ _ (by omega)]
        simp only [frameBytes,dif_pos hk]
    · rw [dif_neg hk,Environment.writeBytes_frame _ _ _ _ (by omega)]
      simp only [frameBytes,dif_neg hk]






end Solidity.Yul.Adapters.P6ByteMemory
