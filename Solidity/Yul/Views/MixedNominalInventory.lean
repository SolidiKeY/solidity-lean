import Solidity.Yul.Views.FixedNominalStruct
import Solidity.Yul.Views.FixedNominalInventoryLaws

/-! Mixed fixed/nominal struct snapshots feed existing typed inventory updates.
All other objects retain the previous dispatcher. Retained original capacity and
actual Source writes are unchanged; this is not whole-language admission. -/
namespace Solidity.Yul.Views.MixedNominalInventory

def decode {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (m : ByteView) (base : Nat) :
    Option (InventoryObject p τ) :=
  match τ with
  | .struct l name => FixedNominalMember.snapshotStruct p es l name m base
  | σ => FixedNominalInventory.decode p es σ m base

end Solidity.Yul.Views.MixedNominalInventory
