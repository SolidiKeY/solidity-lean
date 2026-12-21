import Solidity.Yul.Views.NominalInventory

/-! Exact nominal snapshot reencoding and actual whole-source writeback laws. -/
namespace Solidity.Yul.Views.NominalInventory


theorem snapshot_encode {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (name : Source.DeclName) (k : Option Nat) (n : Nat)
    (hl : ∀ z,k=some z → z=n) (bound : n<2^256)
    (old : Fin n → Source.Val E.layout (.udvt name)) (m : ByteView) (base : Nat)
    (declared : NominalMemory.declaredUDVT E name=true)
    (supported : CanonicalScalarType E.layout (E.layout.underlying name))
    (header : arrayLengthChoice k m base=n)
    (encoded : ∀ i,(old i).word=some (mload m (base+arrayPayloadOffset k+i.val*32))) :
    (snapshot p name k m base).map InventoryObject.data =
      some (memberArrayData E.layout (.udvt name) k n hl old) := by
  first
  | solve | simp only [snapshot,declared,header]
  | solve | decide
  | solve | omega
  | solve | rfl
  | cases header
    unfold snapshot
    simp only [declared,↓reduceIte]
    rw [dif_pos bound,Option.pmap_some' (NominalMemory.array_decode_encode E.layout name supported _ m _ old encoded)]
    rfl





theorem writeback_MemOK {E : Source.Env} {Γ : Source.RCtx} {origin : Source.Heap E.layout}
    (H : Source.HeapTy) (s : Source.EMState E Γ) (allocated : Placement origin)
    (p : Placement s.2.heap) (history : RetainedAllocation allocated p)
    (es : List (MixedHeapEntry p)) (m : ByteView)
    (result : Except Source.Halt Unit × Source.EMState E Γ)
    (prepared : writeback s allocated p history es m = some result)
    (ok : Source.MemOK E H s) : Source.MemOK E H result.2 := by
  obtain ⟨us,decoded,same⟩ := Option.map_eq_some_iff.mp prepared
  subst result
  exact runInventoryUpdates_MemOK us H s (fun u _ => u.object.image.dataOK) ok

end Solidity.Yul.Views.NominalInventory
