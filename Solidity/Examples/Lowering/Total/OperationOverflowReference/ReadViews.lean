import Solidity.Correctness.Lowering.Total.OperationOverflowReference.ReadViews

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.ReadViews
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def u8 : IntTy := ⟨false, 8, by decide⟩
private def pending (D : Layout) :
    Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal D (.int u8) :=
  .wideInt false (.int 256 (by decide))

example (E : Env) (s : Storage E.layout E.cellTy) (p : SPath) :
    (StoreView.mk s []).cell p = (s.cell p).map embed ∧
    (StoreView.mk s []).read p = (s.read p).map embed :=
  ⟨cell_original s p, read_original s p⟩

/-- A newest clear hides an older value, including any backing cell. -/
example (E : Env) (s : Storage E.layout E.cellTy) (p : SPath)
    (v : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
      E.layout (E.cellTy p)) :
    lookupPatch p [⟨p, none⟩, ⟨p, some v⟩] = some none ∧
    (StoreView.mk s [⟨p, none⟩, ⟨p, some v⟩]).cell p = none ∧
    (StoreView.mk s [⟨p, none⟩, ⟨p, some v⟩]).read p =
      (Val.default E.layout (E.cellTy p)).map embed :=
  ⟨lookupPatch_head p none _, cell_head s p none _, read_cleared s p _⟩

/-- Clearing a typed integer cell defaults even over nonzero backing data. -/
example (E : Env) (p : SPath) (h : E.cellTy p = .int u8) :
    let v : Val E.layout (E.cellTy p) := h.symm ▸ .int 7 (by decide)
    (StoreView.mk (Storage.empty.write p v) [⟨p, none⟩]).read p =
      some (h.symm ▸ .original (.int 0 (by decide))) := by
  dsimp only
  rw [read_cleared]
  generalize E.cellTy p = τ at h ⊢
  cases h
  rfl

/-- Reading a present pending value neither defaults nor narrows it. -/
example (E : Env) (p : SPath) (h : E.cellTy p = .int u8) :
    let v := h.symm ▸ pending E.layout
    (StoreView.mk Storage.empty [⟨p, some v⟩]).read p = some v ∧
      project (pending E.layout) = none := by
  constructor
  · simp only [StoreView.read, cell_head]
  · exact project_wide_out_of_range u8 false 256 (by decide) (by decide)

/-- A type with no Source default stays absent after clearing. -/
example (E : Env) (p : SPath) (s : Storage E.layout E.cellTy)
    (h : Val.default E.layout (E.cellTy p) = none) :
    (StoreView.mk s [⟨p, none⟩]).read p = none := by
  rw [read_cleared, h]
  rfl

example (E : Env) (p q : SPath) (h : q ≠ p) (rest : List (CellPatch E)) :
    lookupPatch p (⟨q, none⟩ :: rest) = lookupPatch p rest :=
  lookupPatch_other p q h none rest

example (E : Env) (s : Heap E.layout) (a next : Nat) :
    (HeapView.mk s [] next).get a = (s.get a).map (fun ⟨τ, d⟩ => ⟨τ, embedData d⟩) :=
  heap_original s a next

/-- Duplicate addresses select the newest object without projecting its contents. -/
example (E : Env) (s : Heap E.layout) (a next : Nat) :
    (HeapView.mk s [(a, ⟨.int u8, .val (pending E.layout)⟩),
      (a, ⟨.bool, .val (.original (.bool false))⟩)] next).get a =
      some ⟨.int u8, .val (pending E.layout)⟩ := heap_head s a next _ _

example (E : Env) (a b : Nat) (h : b ≠ a) (x : HeapObject E) (rest) :
    lookupObject a ((b, x) :: rest) = lookupObject a rest :=
  lookupObject_other a b h x rest

example (E : Env) :
    (HeapView.mk (E := E) Heap.empty [] 0).at 0 .bool =
      .error (.stuck "dangling memory reference") ∧
    (HeapView.mk (E := E) Heap.empty [(0, ⟨.int u8, .val (pending E.layout)⟩)] 1).at
      0 .bool = .error (.stuck "memory object type") ∧
    (HeapView.mk (E := E) Heap.empty [(0, ⟨.int u8, .val (pending E.layout)⟩)] 1).at
      0 (.int u8) = .ok (.val (pending E.layout)) := ⟨rfl, rfl, rfl⟩

end Solidity.Examples.Lowering.Total.OperationOverflowReference.ReadViews
