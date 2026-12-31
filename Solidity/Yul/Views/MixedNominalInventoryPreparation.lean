import Solidity.Yul.Views.Generic.InventoryHistory
import Solidity.Yul.Views.MixedNominalInventoryTransport
import Solidity.Yul.Views.MixedNominalInventoryUnchanged
import Solidity.Yul.Views.FixedNominalInventoryPreparation

/-! Actual owner invariants compute mixed struct images through the existing
heap preparer. Field-word existence reuses fixed, nominal and pointer facts;
coverage/unique enumeration and Source roundtrip are derived, not supplied. -/
namespace Solidity.Yul.Views.MixedNominalInventory

theorem member_exists {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (τ : Source.STy) (supported : FixedNominalMember.Supported E τ) (v : Source.Val E.layout τ)
    (ok : Source.Val.RefOK E h.ty v) : ∃ w,MemoryElement p v w := by
  first | solve | simp only
        | cases τ with
          | fixed f => exact FixedInventory.fixed_element_exists p f v
          | udvt name => exact FixedNominalInventory.nominal_element_exists p name supported.2 v
          | _ => exact supportedElement_exists p supported v ok

theorem prepareFields_supported {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    {τs : List Source.STy} (fs : Source.DataList E.layout τs) (supported : ∀ τ ∈ τs, FixedNominalMember.Supported E τ)
    (inner : fs.AllVal) (ok : Source.DataListOK E h.ty fs) : (prepareFields p τs fs).isSome := by
  induction τs with
  | nil => cases fs; rfl
  | cons τ τs ih =>
    cases fs with
    | cons d ds =>
      obtain ⟨⟨v,same⟩,restInner⟩ := inner
      subst d
      cases ok with
      | cons headOK tailOK =>
        cases headOK with
        | val refOK =>
          obtain ⟨w,element⟩ := member_exists p τ (supported τ List.mem_cons_self) v refOK
          obtain ⟨head,one⟩ := Option.isSome_iff_exists.mp (prepareMember_complete p v w element)
          obtain ⟨tail,rest⟩ := Option.isSome_iff_exists.mp (ih ds (fun σ member => supported σ (List.mem_cons_of_mem _ member)) restInner tailOK)
          change ((prepareMember p (.val v)).bind _).isSome
          rw [one]
          simp only [Option.bind_some,rest,Option.map_some,Option.isSome_some]

theorem image_prepared {E : Source.Env} {h : Source.Heap E.layout} (p : Placement h)
    (a : Nat) (τ : Source.STy) (d : Source.Data E.layout τ) (found : h.get a=some ⟨τ,d⟩)
    (supported : TypeSupported E τ) (inner : Source.Data.Inner d) (ok : Source.DataOK E h.ty d) :
    (prepareHeapImage p a τ d found).isSome := by
  first | solve | simp only
        | cases τ with
          | struct l name =>
            cases d with
            | val v => exact False.elim (no_value_memory_shape v _ (p.typed a _ _ found))
            | struct fs =>
              change ((prepareFields p _ fs).map _).isSome
              rw [Option.isSome_map]
              cases ok with
              | struct fieldsOK => exact prepareFields_supported p fs supported inner fieldsOK
          | _ => exact FixedNominalInventory.image_prepared p a _ d found supported inner ok

/-- The mixed struct profile as one decoder; every inventory law is the codec's. -/
abbrev codec {E : Source.Env} : InventoryCodec E :=
  ⟨decode,TypeSupported E,decode_raw,object_unchanged,decode_transport,image_prepared⟩

/-- Actual successful snapshot refresh transports the concrete field decoder,
including its None result, without a caller-supplied output agreement. -/
theorem snapshotStep_fields {E : Source.Env} {Γ : Source.RCtx} {origin : Source.Heap E.layout}
    (allocated : Placement origin) (s : Source.EMState E Γ) (c : SnapshotCursor allocated s)
    (m : ByteView) (next : Σ t,SnapshotCursor allocated t)
    (step : InventoryDecoder.snapshotStep codec.decode allocated s c m=some next) (τs : List Source.STy) (raw : ByteView) (base : Nat) :
    FixedNominalMember.decodeFields next.2.placement next.2.entries τs raw base=
      FixedNominalMember.decodeFields c.placement c.entries τs raw base := by
  first | solve | simp only
        | rw [codec.snapshotStep_eq] at step
          obtain ⟨us,decoded,same⟩ := Option.map_eq_some_iff.mp step
          subst next
          exact fields_transport c.placement _ c.entries _
            (realizeInventory_decoder allocated c.placement c.history us s.2.heap c.placement c.history rfl c.entries)
            τs raw base

end Solidity.Yul.Views.MixedNominalInventory
