import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapSpaces

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.HeapSpaces
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

private def u8 : IntTy := ⟨false, 8, by decide⟩
private def pendingHeap (E : Env) : HeapView E :=
  ((HeapView.ofHeap Heap.empty).alloc
    ⟨.int u8, .val (.wideInt false (.int 256 (by decide)))⟩).1
private def seed (E : Env) : HeapSpaces E := ⟨[(0, pendingHeap E)], 0, 1⟩

example (E : Env) (s : Heap E.layout) :
    (HeapSpaces.ofHeap s).get 0 = some (.ofHeap s) ∧ (HeapSpaces.ofHeap s).Bounded :=
  ⟨spaces_original s, spaces_original_bounded s⟩

example (E : Env) (s : HeapSpaces E) :
    (s.installEmpty).1.active = s.next ∧ (s.installEmpty).1.next = s.next + 1 ∧
      (s.installEmpty).2 = s.active ∧
      (s.installEmpty).1.get s.next = some (.ofHeap Heap.empty) := install_exact s

example (E : Env) (s : HeapSpaces E) (id : Nat) (h : id ≠ s.next) :
    (s.installEmpty).1.get id = s.get id := install_other s id h

example (E : Env) (s : HeapSpaces E) (h : s.Bounded) (saved : Nat) :
    (s.installEmpty).1.Bounded ∧ (s.restoreSpace saved).Bounded :=
  ⟨install_bounded s h, restore_bounded s h saved⟩

example (E : Env) (s : HeapSpaces E) (saved : Nat) :
    (s.restoreSpace saved).next = s.next ∧ (s.restoreSpace saved).active = saved :=
  ⟨restore_next s saved, restore_active s saved⟩

example (E : Env) (heaps : List (Nat × HeapView E)) (id : Nat)
    (h : ∀ entry ∈ heaps, entry.1 ≠ id) : lookupSpace id heaps = none :=
  lookupSpace_absent heaps id h

example (E : Env) (s : HeapSpaces E) (h : s.Bounded) :
    s.get s.next = none ∧
      (s.installEmpty).1.restoreSpace (s.installEmpty).2 = { s with next := s.next + 1 } :=
  ⟨install_fresh s h, restore_install s h⟩

/-- The caller's pending object is retained while address zero in the new space is absent. -/
example (E : Env) :
    ((seed E).installEmpty).1.get 0 = some (pendingHeap E) ∧
    ((seed E).installEmpty).1.get 1 = some (.ofHeap Heap.empty) ∧
    (pendingHeap E).get 0 = some ⟨.int u8, .val (.wideInt false (.int 256 (by decide)))⟩ ∧
    (HeapView.ofHeap (E := E) Heap.empty).get 0 = none := ⟨rfl, rfl, rfl, rfl⟩

/-- Nested saved IDs restore the caller's exact pending heap without rewinding the counter. -/
example (E : Env) :
    let outer := (seed E).installEmpty
    let inner := outer.1.installEmpty
    let restored := (inner.1.restoreSpace inner.2).restoreSpace outer.2
    restored.heaps = (seed E).heaps ∧ restored.active = 0 ∧ restored.next = 3 :=
  ⟨rfl, rfl, rfl⟩

example (E : Env) (s : HeapSpaces E) (saved id : Nat) (h : id ≠ s.active) :
    (s.restoreSpace saved).get id = s.get id := restore_other s saved id h

example (E : Env) (heaps : List (Nat × HeapView E)) (id removed : Nat) (h : id ≠ removed) :
    lookupSpace id (heaps.filter (fun entry => entry.1 != removed)) = lookupSpace id heaps :=
  lookupSpace_filter_other heaps id removed h

/-- Restoring removes every shadow entry for the completed child space. -/
example (E : Env) :
    let s : HeapSpaces E := ⟨[(1, pendingHeap E), (1, .ofHeap Heap.empty),
      (0, pendingHeap E)], 1, 2⟩
    (s.restoreSpace 0).get 1 = none ∧ (s.restoreSpace 0).get 0 = some (pendingHeap E) :=
  ⟨rfl, rfl⟩

end Solidity.Examples.Lowering.Total.OperationOverflowReference.HeapSpaces
