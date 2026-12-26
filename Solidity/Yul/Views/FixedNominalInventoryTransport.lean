import Solidity.Yul.Views.FixedNominalInventoryLaws
import Solidity.Yul.Views.FixedInventoryTransport

/-! Nominal decoding transported through actual typed heap/image refresh.
The internal member equation is instantiated by the existing concrete realizer;
it is not an inverse, output-view or safety premise at the public entry point. -/
namespace Solidity.Yul.Views.FixedNominalInventory

theorem snapshot_transport {E : Source.Env} {h h' : Source.Heap E.layout}
    (p : Placement h) (q : Placement h') (types : h'.ty=h.ty) (addresses : q.address=p.address)
    (name : Source.DeclName) (k : Option Nat) (m : ByteView) (base : Nat) :
    snapshot q name k m base=(snapshot p name k m base).map (InventoryObject.transport q types addresses) := by
  first
  | solve | simp only [snapshot]
  | solve | decide
  | solve | omega
  | solve | rfl
  | unfold snapshot
    by_cases declared : NominalMemory.declaredUDVT E name=true
    · simp only [declared,↓reduceIte]
      by_cases bound : arrayLengthChoice k m base<2^256
      · simp only [dif_pos bound]
        by_cases absent : FixedNominalMemory.decodeArray E.layout name (arrayLengthChoice k m base) m
            (base+arrayPayloadOffset k)=none
        · rw [Option.pmap_none' absent,Option.pmap_none' absent]
          rfl
        · obtain ⟨values,decoded⟩ := Option.ne_none_iff_exists'.mp absent
          rw [Option.pmap_some' decoded,Option.pmap_some' decoded]
          rfl
      · simp only [dif_neg bound,Option.map_none]
    · simp only [declared,Bool.false_eq_true,↓reduceIte,Option.map_none]

theorem decode_transport {E : Source.Env} {h h' : Source.Heap E.layout}
    (p : Placement h) (q : Placement h') (types : h'.ty=h.ty) (addresses : q.address=p.address)
    (es : List (MixedHeapEntry p)) (qs : List (MixedHeapEntry q))
    (members : ∀ τ w,decodeExtendedMemoryMember q qs τ w=decodeExtendedMemoryMember p es τ w)
    (τ : Source.STy) (m : ByteView) (base : Nat) :
    decode q qs τ m base=(decode p es τ m base).map (InventoryObject.transport q types addresses) := by
  unfold decode
  split <;> first
    | exact snapshot_transport p q types addresses _ _ m base
    | exact FixedInventory.decode_transport p q types addresses es qs members _ m base

end Solidity.Yul.Views.FixedNominalInventory
