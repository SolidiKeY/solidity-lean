import Solidity.Yul.Views.Generic.InventoryHistory
import Solidity.Yul.Views.NominalInventoryTransport
import Solidity.Yul.Views.NominalInventoryUnchanged
import Solidity.Yul.Views.HeapPreparationMemOK

/-! Existing finite heap preparation for the nominal decoder profile. Images,
coverage and unique root enumeration are derived from the actual heap and owner
MemOK, never supplied as output laws or a replacement ownership model. -/
namespace Solidity.Yul.Views.NominalInventory

theorem scalar_no_location {D : Source.Layout} {τ : Source.STy}
    (supported : CanonicalScalarType D τ) : τ.loc?=none := by
  first
  | solve | simp only [CanonicalScalarType] at supported ⊢
  | solve | rfl
  | cases τ <;> first | rfl | cases supported

theorem nominal_element_exists {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (name : Source.DeclName) (supported : CanonicalScalarType E.layout (E.layout.underlying name))
    (v : Source.Val E.layout (.udvt name)) : ∃ w,MemoryElement p v w := by
  cases v with
  | udvt inner =>
    have noLoc := scalar_no_location supported
    have ok : Source.Val.RefOK E h.ty inner := Source.Val.refOK_of_loc noLoc inner
    obtain ⟨w,element⟩ := supportedElement_exists p (Or.inr supported) inner ok
    have encoded : inner.word=some w := by
      cases element with
      | scalar _ _ word => exact word
      | pointer loc _ _ _ _ => rw [noLoc] at loc; cases loc
    exact ⟨w,.scalar _ w encoded⟩
  | memRef loc _ | storRef loc _ | cdRef loc _ _ => cases loc

theorem nominal_image_prepared {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (a : Nat) (name : Source.DeclName) (k : Option Nat)
    (d : Source.Data E.layout (.array .memory (.udvt name) k))
    (found : h.get a=some ⟨_,d⟩)
    (supported : CanonicalScalarType E.layout (E.layout.underlying name))
    (inner : Source.Data.Inner d) : (prepareHeapImage p a _ d found).isSome := by
  cases d with
  | val v => exact False.elim (no_value_memory_shape v _ (p.typed a _ _ found))
  | array n hl xs =>
    change ((prepareFin n _ (fun i => prepareMember p (xs i))).map _).isSome
    rw [Option.isSome_map]
    apply prepareFin_isSome
    intro i
    obtain ⟨v,same⟩ := inner i
    rw [same]
    obtain ⟨w,encoded⟩ := nominal_element_exists p name supported v
    exact prepareMember_complete p v w encoded

theorem image_prepared {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (a : Nat) (τ : Source.STy) (d : Source.Data E.layout τ) (found : h.get a=some ⟨τ,d⟩)
    (supported : TypeSupported E τ) (inner : Source.Data.Inner d) (ok : Source.DataOK E h.ty d) :
    (prepareHeapImage p a τ d found).isSome := by
  cases τ with
  | array l υ k =>
    cases l with
    | memory =>
      cases υ with
      | udvt name => exact nominal_image_prepared p a name k d found supported.2 inner
      | _ => exact prepareHeapImage_supported p a _ d found supported inner ok
    | storage | calldata => exact prepareHeapImage_supported p a _ d found supported inner ok
  | _ => exact prepareHeapImage_supported p a _ d found supported inner ok

/-- The nominal-array profile as one decoder; every inventory law is the codec's. -/
abbrev codec {E : Source.Env} : InventoryCodec E :=
  ⟨decode,TypeSupported E,decode_raw,object_unchanged,decode_transport,image_prepared⟩

end Solidity.Yul.Views.NominalInventory
