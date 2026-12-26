import Solidity.Yul.Views.InventoryRealization
import Solidity.Yul.Views.NominalMemory

/-! Nominal memory arrays in the typed whole-heap inventory. The declaration
check applies even to empty arrays. Existing canonical dispatch is unchanged;
this additive dispatcher only supplies the previously unsupported UDVT arrays.
Successful preparations use the existing retained extent check and real heap
write sequence, including its complete source success/error result. -/
namespace Solidity.Yul.Views.NominalInventory

def snapshot {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (name : Source.DeclName) (k : Option Nat) (m : ByteView) (base : Nat) :
    Option (InventoryObject p (.array .memory (.udvt name) k)) :=
  let n := arrayLengthChoice k m base
  if NominalMemory.declaredUDVT E name then
    if bound : n < 2^256 then
      (NominalMemory.decodeArray E.layout name n m (base+arrayPayloadOffset k)).pmap
        (fun values decoded =>
          ⟨.array n (snapshotLengthChoice k m base) (fun i => .val (values i)),
            .array k.isNone n, .array n (snapshotLengthChoice k m base) _,
            .words _ _ (.array n (snapshotLengthChoice k m base) bound values
              (fun i => mload m (base+arrayPayloadOffset k+i.val*32))
              (fun i => .scalar (values i) _
                (NominalMemory.array_word E.layout name n m _ values decoded i)))⟩)
        (fun _ member => member)
    else none
  else none

def decode {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (m : ByteView) (base : Nat) :
    Option (InventoryObject p τ) :=
  match τ with
  | .array .memory (.udvt name) k => snapshot p name k m base
  | σ => decodeInventoryObject p es σ m base

end Solidity.Yul.Views.NominalInventory
