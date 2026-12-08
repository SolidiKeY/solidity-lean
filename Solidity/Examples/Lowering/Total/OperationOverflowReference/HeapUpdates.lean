import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapUpdates

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.HeapUpdates
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

private def u8 : IntTy := ⟨false, 8, by decide⟩
private def pending (E : Env) : HeapObject E :=
  ⟨.int u8, .val (.wideInt false (.int 256 (by decide)))⟩
private def initial (E : Env) : HeapView E := HeapView.ofHeap Heap.empty

/-- The allocated object remains pending and the old address was absent. -/
example (E : Env) :
    ((initial E).alloc (pending E)).2 = 0 ∧
    ((initial E).alloc (pending E)).1.next = 1 ∧
    ((initial E).alloc (pending E)).1.get 0 = some (pending E) ∧
    (initial E).get 0 = none :=
  ⟨rfl, rfl, Candidate.alloc_get _ _, reachable_alloc_fresh (.original _) (pending E)⟩

/-- Both missing-object and wrong-type writes return the complete unchanged heap. -/
example (E : Env) :
    (initial E).put 0 (pending E) =
      (.error (.stuck "memory write type"), initial E) ∧
    let s := ((initial E).alloc ⟨.bool, .val (.original (.bool true))⟩).1
    s.put 0 (pending E) = (.error (.stuck "memory write type"), s) := ⟨rfl, rfl⟩

/-- A successful write replaces a pending object without changing the next address. -/
example (E : Env) :
    let s := ((initial E).alloc (pending E)).1
    let x : HeapObject E := ⟨.int u8, .val (.original (.int 9 (by decide)))⟩
    (s.put 0 x).1 = .ok () ∧ (s.put 0 x).2.get 0 = some x ∧
      (s.put 0 x).2.next = 1 := ⟨rfl, rfl, rfl⟩

example (E : Env) (s : Heap E.layout) (x : HeapObject E) :
    (HeapView.ofHeap s).Bounded ∧ ((HeapView.ofHeap s).alloc x).1.Bounded :=
  ⟨bounded_ofHeap s, bounded_alloc _ (bounded_ofHeap s) x⟩

example (E : Env) (s : HeapView E) (x : HeapObject E) (a : Nat) (h : a ≠ s.next) :
    (s.alloc x).1.get a = s.get a := Candidate.alloc_other s x a h

example (E : Env) (s : HeapView E) (a : Nat) (x : HeapObject E)
    (h : s.ty a = some x.1) :
    s.put a x = (.ok (), { s with objects := (a, x) :: s.objects }) ∧
      (s.put a x).2.get a = some x ∧ (s.put a x).2.next = s.next :=
  ⟨put_success s a x h, put_get s a x h, put_next s a x⟩

example (E : Env) (s : HeapView E) (a : Nat) (x : HeapObject E)
    (h : s.ty a ≠ some x.1) :
    s.put a x = (.error (.stuck "memory write type"), s) := put_failure s a x h

example (E : Env) (s : HeapView E) (a b : Nat) (x : HeapObject E) (h : b ≠ a) :
    (s.put a x).2.get b = s.get b := put_other s a b x h

/-- Heap-local reachability derives bounds after successful or failed writes. -/
example (E : Env) (s : HeapView E) (h : HeapReachable s) (a : Nat) (x : HeapObject E) :
    (s.put a x).2.Bounded ∧ HeapReachable (s.put a x).2 :=
  ⟨bounded_put s (reachable_bounded h) a x, .put h a x⟩

example (E : Env) (s : HeapView E) (h : HeapReachable s) (x : HeapObject E) :
    HeapReachable (s.alloc x).1 ∧ s.get (s.alloc x).2 = none :=
  ⟨.alloc h x, reachable_alloc_fresh h x⟩

example (E : Env) (s : Heap E.layout) (x : Σ τ, Data E.layout τ) (a : Nat) :
    ((HeapView.ofHeap s).alloc ⟨x.1, embedData x.2⟩).1.get a =
      ((s.alloc x).1.get a).map (fun ⟨τ, d⟩ => ⟨τ, embedData d⟩) :=
  alloc_original_get s x a

example (E : Env) :
    let s := ((initial E).alloc (pending E)).1
    let failed := s.put 0 ⟨.bool, .val (.original (.bool false))⟩
    let allocated := failed.2.alloc (pending E)
    failed.1 = .error (.stuck "memory write type") ∧
      allocated.2 = 1 ∧ allocated.1.next = 2 ∧
      allocated.1.get 0 = some (pending E) ∧ allocated.1.get 1 = some (pending E) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (E : Env) (s : HeapView E) (a b : Nat) (x : HeapObject E) :
    (s.put a x).2.ty b = s.ty b := put_ty s a b x

example (E : Env) (s : Heap E.layout) (a b : Nat)
    (x : Σ τ, Data E.layout τ) (h : s.ty a = some x.1) :
    (HeapView.ofHeap s).ty a = s.ty a ∧
    ((HeapView.ofHeap s).put a ⟨x.1, embedData x.2⟩).2.get b =
      ((s.write a x.2 h).get b).map (fun ⟨τ, d⟩ => ⟨τ, embedData d⟩) :=
  ⟨ty_original s a, put_original_get s a b x h⟩

end Solidity.Examples.Lowering.Total.OperationOverflowReference.HeapUpdates
