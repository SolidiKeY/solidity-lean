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

example (E : Env) (s : HeapSpaces E) (heap : HeapView E) :
    (s.replaceActive heap).get s.active = some heap ∧
      (s.replaceActive heap).active = s.active ∧ (s.replaceActive heap).next = s.next :=
  ⟨replace_active s heap, replace_ids s heap⟩

example (E : Env) (s : HeapSpaces E) (heap : HeapView E) (id : Nat)
    (h : id ≠ s.active) : (s.replaceActive heap).get id = s.get id :=
  replace_other s heap id h

example (E : Env) (s : HeapSpaces E) (before after : HeapView E)
    (h : s.get s.active = some before) (hb : s.Bounded) :
    (s.replaceActive after).Bounded :=
  replace_bounded s after hb (active_bound s before h hb)

example (E : Env) (s : HeapSpaces E) (heap : HeapView E) (saved : Nat) :
    (s.replaceActive heap).restoreSpace saved = s.restoreSpace saved :=
  restore_replace s heap saved

example (E : Env) (s : HeapSpaces E) (heap : HeapView E) (hb : s.Bounded) :
    ((s.installEmpty).1.replaceActive heap).restoreSpace (s.installEmpty).2 =
      { s with next := s.next + 1 } := restore_reached_child s heap hb

example (E : Env) (s : HeapSpaces E) (heap : HeapView E) (x : HeapObject E)
    (h : s.get s.active = some heap) :
    s.allocActive x = some ((heap.alloc x).2, s.replaceActive (heap.alloc x).1) :=
  allocActive_run s heap x h

example (E : Env) (s : HeapSpaces E) (heap : HeapView E) (a : Nat) (x : HeapObject E)
    (h : s.get s.active = some heap) (ht : heap.ty a = some x.1) :
    s.putActive a x = some (.ok (),
      s.replaceActive { heap with objects := (a, x) :: heap.objects }) :=
  putActive_success s heap a x h ht

example (E : Env) (s : HeapSpaces E) (heap : HeapView E) (a : Nat) (x : HeapObject E)
    (h : s.get s.active = some heap) (ht : heap.ty a ≠ some x.1) :
    s.putActive a x = some (.error (.stuck "memory write type"), s) :=
  putActive_failure s heap a x h ht

example (E : Env) (s : HeapSpaces E) (a : Nat) (x : HeapObject E)
    (h : s.get s.active = none) : s.allocActive x = none ∧ s.putActive a x = none :=
  ⟨allocActive_absent s x h, putActive_absent s a x h⟩

/-- Missing registry membership is distinct from an existing heap's missing object. -/
example (E : Env) (x : HeapObject E) :
    (HeapSpaces.mk [] 7 8).allocActive x = none ∧
    (HeapSpaces.mk [] 7 8).putActive 0 x = none := ⟨rfl, rfl⟩

/-- The newer empty heap hides the older pending object; failure retains both entries. -/
example (E : Env) :
    let s : HeapSpaces E := ⟨[(0, .ofHeap Heap.empty), (0, pendingHeap E)], 0, 1⟩
    s.putActive 0 ⟨.int u8, .val (.wideInt false (.int 257 (by decide)))⟩ =
      some (.error (.stuck "memory write type"), s) := rfl

/-- Child allocation uses address zero without changing the parent's pending address zero. -/
example (E : Env) (x : HeapObject E) :
    ((seed E).installEmpty).1.allocActive x =
      some (0, ⟨[(1, (HeapView.ofHeap Heap.empty).alloc x |>.1),
        (1, .ofHeap Heap.empty), (0, pendingHeap E)], 1, 2⟩) := rfl

/-- A successful write keeps the reached wide value and the older shadow heap. -/
example (E : Env) :
    let x : HeapObject E := ⟨.int u8, .val (.wideInt false (.int 257 (by decide)))⟩
    (seed E).putActive 0 x = some (.ok (),
      ⟨[(0, { pendingHeap E with objects := (0, x) :: (pendingHeap E).objects }),
        (0, pendingHeap E)], 0, 1⟩) := rfl

example (E : Env) (s t : HeapSpaces E) (x : HeapObject E) (a : Nat)
    (hb : s.Bounded) (hr : s.allocActive x = some (a, t)) :
    t.active = s.active ∧ t.next = s.next ∧ t.Bounded ∧
      ∀ id, id ≠ s.active → t.get id = s.get id := allocActive_state s t x a hb hr

example (E : Env) (s t : HeapSpaces E) (x : HeapObject E) (a : Nat)
    (r : R Unit) (hb : s.Bounded) (hr : s.putActive a x = some (r, t)) :
    t.active = s.active ∧ t.next = s.next ∧ t.Bounded ∧
      ∀ id, id ≠ s.active → t.get id = s.get id := putActive_state s t x a r hb hr

example (E : Env) (heap : Heap E.layout) : SpaceWellFormed (HeapSpaces.ofHeap heap) [] :=
  space_original_wf heap

example (E : Env) (s : HeapSpaces E) (stack : List Nat) (h : SpaceWellFormed s stack)
    (heap : HeapView E) (hh : HeapReachable heap) :
    SpaceWellFormed (s.replaceActive heap) stack := space_replace_wf h heap hh

example (E : Env) (s : HeapSpaces E) (stack : List Nat) (h : SpaceWellFormed s stack) :
    SpaceWellFormed (s.installEmpty).1 (s.active :: stack) := space_enter_wf h

example (E : Env) (s : HeapSpaces E) (saved : Nat) (stack : List Nat)
    (h : SpaceWellFormed s (saved :: stack)) :
    SpaceWellFormed (s.restoreSpace saved) stack := space_leave_wf h

example (E : Env) (s : HeapSpaces E) (stack : List Nat) (h : HeapSpaceReachable s stack) :
    SpaceWellFormed s stack := space_reachable_wf h

example (E : Env) (s : HeapSpaces E) (stack : List Nat) (h : HeapSpaceReachable s stack) :
    ∃ heap, s.get s.active = some heap ∧ HeapReachable heap ∧ heap.Bounded :=
  space_reachable_active h

example (E : Env) (s : HeapSpaces E) (stack : List Nat) (h : HeapSpaceReachable s stack)
    (a : Nat) (x : HeapObject E) : s.allocActive x ≠ none ∧ s.putActive a x ≠ none :=
  space_reachable_operations h a x

/-- Allocation, a failed child write and two matching returns retain pending parent data. -/
example (E : Env) :
    let initial := HeapSpaces.ofHeap (E := E) Heap.empty
    let parent := initial.replaceActive (pendingHeap E)
    let child := (parent.installEmpty).1
    let reached := child.replaceActive (pendingHeap E)
    let nested := (reached.installEmpty).1
    let restored := (nested.restoreSpace reached.active).restoreSpace parent.active
    HeapSpaceReachable restored [] ∧ restored.get 0 = some (pendingHeap E) ∧
      restored.active = 0 ∧ restored.next = 3 := by
  let initial := HeapSpaces.ofHeap (E := E) Heap.empty
  let parent := initial.replaceActive (pendingHeap E)
  let child := (parent.installEmpty).1
  let reached := child.replaceActive (pendingHeap E)
  let x : HeapObject E := ⟨.int u8, .val (.wideInt false (.int 256 (by decide)))⟩
  have hp : HeapSpaceReachable parent [] :=
    .alloc (.original Heap.empty) x (by rfl)
  have hc : HeapSpaceReachable child [parent.active] := .enter hp
  have hr : HeapSpaceReachable reached [parent.active] := .alloc hc x (by rfl)
  have hf : HeapSpaceReachable reached [parent.active] :=
    .put (a := 0) (r := .error (.stuck "memory write type")) hr
      ⟨.bool, .val (.original (.bool false))⟩ (by rfl)
  have hn : HeapSpaceReachable (reached.installEmpty).1 [reached.active, parent.active] :=
    .enter hf
  exact ⟨.leave (.leave hn), rfl, rfl, rfl⟩

end Solidity.Examples.Lowering.Total.OperationOverflowReference.HeapSpaces
