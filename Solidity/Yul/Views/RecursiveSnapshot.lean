import Solidity.Yul.Views.RecursiveRootPaths
import Solidity.Yul.Views.Generic.Plan

/-! The one storage family: declared roots with nested structs and primitive dynamic
arrays. A primitive root or primitive array is a `.leaf`; a struct with dynamic members is a `.strct`. -/
namespace Solidity.Yul.Views

/-- All enclosing fixed fields and headers occur ONCE. Both nested members and
ordinary primitive roots contribute live elements from their full source path. -/
abbrev RecursiveComputedStorage.inventory {E ds d active a} (r : @RecursiveComputedStorage E ds d active a) :
    Generic.OwnershipInterface E a where
  roots := r.registrations
  roots_bank := r.bank_agreement
  Entry := {entry // entry ∈ r.headerTrace}
  entries := r.headerTrace.attach
  path := fun entry => entry.val.1
  header := fun entry => (r.header entry).registration a
  header_root := r.header_member
  header_word := fun entry => (r.header entry).registration_cell a
  elements := fun entry fixed n => (r.header entry).elements fixed a n
  elements_bank := by
    intro entry fixed n c inside
    unfold Source.Env.transientRoot
    rw [(r.header entry).elements_root fixed a n c inside]
    exact r.bank_agreement _ (r.header_member entry)
  readLen := by
    intro Γ F s m entry here view
    subst here
    have bank := r.bank_agreement _ (r.header_member entry)
    rw [PathPrimitiveHeader.registration_path] at bank
    exact (r.header entry).readLen_view F s m bank view

theorem RecursiveComputedStorage.live_member {E ds d active a} (r : @RecursiveComputedStorage E ds d active a)
    (fixed : Roadmap.Evm.Fixed) (m : SlotView) (entry : {entry // entry ∈ r.headerTrace}) (c)
    (member : c ∈ (r.header entry).elements fixed a (m ((r.header entry).registration a).slot)) :
    c ∈ r.inventory.snapshot fixed m :=
  r.inventory.live_member fixed m entry (List.mem_attach _ _) c member

section Reads
variable {E : Source.Env} {Γ Δ : Source.RCtx} {F : Source.Fr} {I : Generic.OwnershipInterface E F.this}
  {fixed : Roadmap.Evm.Fixed} {written value : Roadmap.Word} {s : Source.EMState E Γ}
  {r : ResidualJournal complementCarrierOwnership}
  (d : Generic.OwnershipPlan F (I.traversal fixed) written value s r) (static : F.static = false)
  {m : SlotView} (same : d.nextRaw = m) (state : Source.EMState E Δ) (reached : state.2 = d.step.1.2.2)
include static same reached

/-- A live integer element of a written inventory reads its decoded word, from any locals. -/
theorem PathIntHeader.read_owned {p t cursor} (h : PathIntHeader E p t cursor) (i : Nat)
    (member : h.element fixed F.this i ∈ I.snapshot fixed m) :
    (Source.readLoc F (Source.Loc.stor (τ := .int t) (h.elementPath i))).run state =
      (.ok (h.element_type i ▸ h.elementValue fixed F.this i (m (h.element fixed F.this i).slot)),state) :=
  h.read_element F state fixed i m (I.bank fixed m _ member) (reached ▸ d.view_at static same _ member)

theorem PathScalarHeader.read_owned {p k cursor} (h : PathScalarHeader E p k cursor) (i : Nat)
    (member : h.element fixed F.this i ∈ I.snapshot fixed m) (v : Source.Val E.layout (E.cellTy (h.elementPath i)))
    (decoded : (h.element fixed F.this i).codec.decode
      ((h.element fixed F.this i).field.findWord (m (h.element fixed F.this i).slot)) = some v) :
    (Source.readLoc F (Source.Loc.stor (τ := k.ty) (h.elementPath i))).run state = (.ok (h.element_type i ▸ v),state) :=
  h.read_decoded F state fixed i m v decoded (I.bank fixed m _ member) (reached ▸ d.view_at static same _ member)

end Reads

end Solidity.Yul.Views
