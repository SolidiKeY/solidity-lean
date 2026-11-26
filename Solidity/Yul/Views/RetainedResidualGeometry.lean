import Solidity.Yul.Views.ResidualMemoryWriteback
import Solidity.Yul.Layout.View
import Solidity.Yul.Layout.Instances.Memory

namespace Solidity.Yul.Views

theorem MixedHeapEntry.bytes_span_at {D : Source.Layout} {h : Source.Heap D} {p : Placement h}
    (entry : MixedHeapEntry p) (root : Nat) (bytes : List UInt8)
    (found : h.get root=some ⟨.bytes .memory,Source.Data.bytes bytes⟩) (same : entry.id=root) :
    entry.image.span=32+bytes.length := by
  cases entry with
  | mk id ty data actual image =>
    dsimp only at same ⊢
    subst id
    have eq := Option.some.inj (found.symm.trans actual)
    cases eq
    exact image.bytes_span

/-- The window lies in this ACTUAL original allocation, past the CURRENT
live byte payload. Original occupancy/address/extent separation derives the
frame even after shrinking to zero; no capacity is inferred from a gap/free
pointer and no current shape falsely retains the old length. -/
theorem retained_byte_padding_disjoint {D : Source.Layout} {origin h : Source.Heap D}
    (allocated : Placement origin) (current : Placement h) (history : RetainedAllocation allocated current)
    (es : List (MixedHeapEntry current)) (root : Nat) (bytes : List UInt8)
    (found : h.get root=some ⟨.bytes .memory,Source.Data.bytes bytes⟩)
    (destination size : Nat) (afterLive : current.address root+32+bytes.length≤destination)
    (withinOwned : destination+size≤allocated.address root+(allocated.shape root).size) :
    ResidualWindowDisjoint current es destination size := by
  have present : (h.cells root).isSome := by change (h.get root).isSome=true; rw [found]; rfl
  intro entry member
  by_cases same : entry.id=root
  · have span := entry.bytes_span_at root bytes found same
    exact Or.inr (Or.inr (Or.inr (by rw [same,span]; omega)))
  · have other : (h.cells entry.id).isSome := by change (h.get entry.id).isSome=true; rw [entry.found]; rfl
    have separated := allocated.separate root entry.id (by rw [←history.occupancy root]; exact present)
      (by rw [←history.occupancy entry.id]; exact other) (Ne.symm same)
    have spanBound := Nat.le_trans (entry.image.fits current entry.id entry.found) (history.fits entry.id other)
    have addressRoot := congrFun history.addresses root
    have addressEntry := congrFun history.addresses entry.id
    rcases separated with left | right
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

/-! Versioned retained-object access through the one recursive layout view.
The current shape determines the read; the original allocation still determines
capacity. The existing writeback and ownership contracts remain available. -/
namespace RetainedLayoutV2

open Solidity.Goals

/-- Every retained object uses the same layout view, indexed by its current shape. -/
def read (P : Shrink.Params) {D : Source.Layout} {h : Source.Heap D}
    (current : Placement h) (a : Nat) (m : Shrink.Phys) : Option Shrink.Tree :=
  Layout.view.geometry.read P (Shrink.memoryShapeLayout (current.shape a))
    ⟨.memory, current.address a, 0⟩ m

/-- The layout view's footprint, rather than a separate per-shape footprint. -/
def cells (P : Shrink.Params) {D : Source.Layout} {h : Source.Heap D}
    (current : Placement h) (a : Nat) (m : Shrink.Phys) : Shrink.Cell → Prop :=
  Layout.view.geometry.cells P (Shrink.memoryShapeLayout (current.shape a))
    ⟨.memory, current.address a, 0⟩ m

/-- All live retained objects, including shrunk and regrown objects, have a
fitting layout read in the successful enumerated image. The bound is against
the actual original allocation, never a neighbouring address or free pointer. -/
theorem readable (P : Shrink.Params) {D : Source.Layout} {origin h : Source.Heap D}
    (allocated : Placement origin) (current : Placement h)
    (history : RetainedAllocation allocated current) (residual image : ByteView)
    (m : Shrink.Phys) (encoded : enumeratedMemoryView current residual = .ok image)
    (a : Nat) (live : (origin.cells a).isSome) :
    (∃ t, (Shrink.memoryShapeLayout (current.shape a)).Fits t ∧
      read P current a (m.withMemory image) = some t) ∧
    current.address a = allocated.address a ∧
    (current.shape a).size ≤ (allocated.shape a).size := by
  have present : (h.cells a).isSome := by rw [history.occupancy a]; exact live
  exact ⟨(Layout.Instances.enumerated P current residual image m encoded).1 a present,
    congrFun history.addresses a, history.fits a present⟩

/-- Distinct original allocations remain disjoint in the layout view, without
identifying the original capacity with the current live shape. -/
theorem separate (P : Shrink.Params) {D : Source.Layout} {origin h : Source.Heap D}
    (allocated : Placement origin) (current : Placement h)
    (history : RetainedAllocation allocated current) (residual image : ByteView)
    (m : Shrink.Phys) (encoded : enumeratedMemoryView current residual = .ok image)
    (a b : Nat) (la : (origin.cells a).isSome) (lb : (origin.cells b).isSome)
    (ne : a ≠ b) :
    Shrink.Apart (cells P current a (m.withMemory image))
      (cells P current b (m.withMemory image)) := by
  exact (Layout.Instances.enumerated P current residual image m encoded).2 a b
    (by rw [history.occupancy a]; exact la) (by rw [history.occupancy b]; exact lb) ne

end RetainedLayoutV2

end Solidity.Yul.Views
