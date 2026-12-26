import Solidity.Yul.Views.FixedNominalInventory

/-! Exact nominal snapshot reencoding and actual whole-source writeback laws. -/
namespace Solidity.Yul.Views.FixedNominalInventory

theorem snapshot_raw {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (name : Source.DeclName) (k : Option Nat) (m : ByteView) (base : Nat)
    (o : InventoryObject p (.array .memory (.udvt name) k))
    (prepared : snapshot p name k m base = some o) : o.image.encode m base = m := by
  unfold snapshot at prepared
  dsimp only at prepared
  split at prepared
  · split at prepared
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
  · cases prepared

theorem snapshot_encode {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (name : Source.DeclName) (k : Option Nat) (n : Nat)
    (hl : ∀ z,k=some z → z=n) (bound : n<2^256)
    (old : Fin n → Source.Val E.layout (.udvt name)) (m : ByteView) (base : Nat)
    (declared : NominalMemory.declaredUDVT E name=true)
    (supported : FixedNominalMemory.ScalarSupported E.layout (E.layout.underlying name))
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
    rw [dif_pos bound,Option.pmap_some' (FixedNominalMemory.array_decode_encode E.layout name supported _ m _ old encoded)]
    rfl

theorem decode_raw {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (es : List (MixedHeapEntry p)) (τ : Source.STy) (m : ByteView) (base : Nat)
    (o : InventoryObject p τ) (prepared : decode p es τ m base=some o) :
    o.image.encode m base=m := by
  unfold decode at prepared
  split at prepared <;> first
    | exact snapshot_raw p _ _ m base o prepared
    | exact FixedInventory.decode_raw p es _ m base o prepared

end Solidity.Yul.Views.FixedNominalInventory
