import Solidity.Yul.Views.FixedInventory

/-! Exact fixed-point snapshot reencoding and actual whole-source writeback laws. -/
namespace Solidity.Yul.Views.FixedInventory

theorem snapshot_raw {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (f : Source.FixTy) (k : Option Nat) (m : ByteView) (base : Nat)
    (o : InventoryObject p (.array .memory (.fixed f) k))
    (prepared : snapshot p f k m base = some o) : o.image.encode m base = m := by
  unfold snapshot at prepared
  dsimp only at prepared
  split at prepared
  · obtain ⟨values,valid,decoded,same⟩ := Option.pmap_eq_some_iff.mp prepared
    subst o
    change wordListView ((if k.isNone then [⟨arrayLengthChoice k m base,_⟩] else []) ++ List.ofFn
      (fun i : Fin (arrayLengthChoice k m base) => mload m (base+arrayPayloadOffset k+i.val*32))) m base = m
    cases k with
    | none =>
      change dynamicUintView (mload m base).val _ (fun i => mload m (base+32+i.val*32)) m base = m
      exact arraySnapshot_reencode none _ _ m base rfl
    | some size => exact decodeStaticUint_reencode size m base
  · cases prepared

theorem snapshot_encode {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (f : Source.FixTy) (k : Option Nat) (n : Nat)
    (hl : ∀ z,k=some z → z=n) (bound : n<2^256)
    (old : Fin n → Source.Val E.layout (.fixed f)) (m : ByteView) (base : Nat)
    (header : arrayLengthChoice k m base=n)
    (encoded : ∀ i,(old i).word=some (mload m (base+arrayPayloadOffset k+i.val*32))) :
    (snapshot p f k m base).map InventoryObject.data =
      some (memberArrayData E.layout (.fixed f) k n hl old) := by
  first
  | solve | simp only [snapshot,header]
  | solve | decide
  | solve | omega
  | solve | rfl
  | cases header
    unfold snapshot
    rw [dif_pos bound,Option.pmap_some' (FixedMemory.array_decode_encode E.layout f _ m _ old encoded)]
    rfl

theorem decode_raw {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (m : ByteView) (base : Nat)
    (o : InventoryObject p τ) (prepared : decode p es τ m base=some o) :
    o.image.encode m base=m := by
  unfold decode at prepared
  split at prepared <;> first
    | exact snapshot_raw p _ _ m base o prepared
    | exact NominalInventory.decode_raw p es _ m base o prepared

end Solidity.Yul.Views.FixedInventory
