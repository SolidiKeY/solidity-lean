import Solidity.Yul.Views.MixedNominalInventory

/-! Successful mixed-struct inventory preparation reconstructs all raw bytes.
Owner safety follows actual typed Source updates, retaining original premises. -/
namespace Solidity.Yul.Views.MixedNominalInventory

theorem decode_raw {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (m : ByteView) (base : Nat)
    (o : InventoryObject p τ) (prepared : decode p es τ m base=some o) :
    o.image.encode m base=m := by
  unfold decode at prepared
  split at prepared <;> first
    | exact FixedNominalMember.snapshotStruct_raw p es _ _ m base o prepared
    | exact FixedNominalInventory.decode_raw p es _ m base o prepared

end Solidity.Yul.Views.MixedNominalInventory
