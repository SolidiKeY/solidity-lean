import Solidity.Correctness.Lowering.Total.OperationOverflowReference.ReadViews

/-! Heap-local updates with retained failure state and derived allocation bounds. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

def HeapView.ofHeap (s : Source.Heap E.layout) : HeapView E := ⟨s, [], s.next⟩

def HeapView.ty (s : HeapView E) (a : Nat) : Option Source.STy :=
  (s.get a).map Sigma.fst

def HeapView.alloc (s : HeapView E) (x : HeapObject E) : HeapView E × Nat :=
  ({ s with objects := (s.next, x) :: s.objects, next := s.next + 1 }, s.next)

/-- Missing and wrongly typed objects share Source.heapPut's exact error. -/
def HeapView.put (s : HeapView E) (a : Nat) (x : HeapObject E) :
    Source.R Unit × HeapView E :=
  if s.ty a = some x.1 then (.ok (), { s with objects := (a, x) :: s.objects })
  else (.error (.stuck "memory write type"), s)

def HeapView.Bounded (s : HeapView E) : Prop :=
  ∀ a, s.next ≤ a → s.get a = none

theorem bounded_ofHeap (s : Source.Heap E.layout) : (HeapView.ofHeap s).Bounded := by
  intro a ha
  change (s.get a).map _ = none
  rw [show s.get a = none from s.bounded a ha]
  rfl

theorem alloc_get (s : HeapView E) (x : HeapObject E) :
    (s.alloc x).1.get (s.alloc x).2 = some x := by
  exact heap_head s.base s.next (s.next + 1) x s.objects

theorem alloc_other (s : HeapView E) (x : HeapObject E) (a : Nat) (h : a ≠ s.next) :
    (s.alloc x).1.get a = s.get a := by
  simp only [HeapView.alloc, HeapView.get, lookupObject, if_neg (Ne.symm h)]

theorem bounded_alloc (s : HeapView E) (hs : s.Bounded) (x : HeapObject E) :
    (s.alloc x).1.Bounded := by
  intro a ha
  have hnext : s.next + 1 ≤ a := ha
  rw [alloc_other s x a (by omega)]
  exact hs a (by omega)

theorem put_success (s : HeapView E) (a : Nat) (x : HeapObject E)
    (h : s.ty a = some x.1) :
    s.put a x = (.ok (), { s with objects := (a, x) :: s.objects }) := by
  simp only [HeapView.put, if_pos h]

theorem put_failure (s : HeapView E) (a : Nat) (x : HeapObject E)
    (h : s.ty a ≠ some x.1) :
    s.put a x = (.error (.stuck "memory write type"), s) := by
  simp only [HeapView.put, if_neg h]

theorem put_next (s : HeapView E) (a : Nat) (x : HeapObject E) :
    (s.put a x).2.next = s.next := by
  unfold HeapView.put
  split <;> rfl

theorem put_get (s : HeapView E) (a : Nat) (x : HeapObject E)
    (h : s.ty a = some x.1) : (s.put a x).2.get a = some x := by
  rw [put_success s a x h]
  exact heap_head s.base a s.next x s.objects

theorem put_other (s : HeapView E) (a b : Nat) (x : HeapObject E) (h : b ≠ a) :
    (s.put a x).2.get b = s.get b := by
  unfold HeapView.put
  split
  · simp only [HeapView.get, lookupObject, if_neg (Ne.symm h)]
  · rfl

theorem bounded_put (s : HeapView E) (hs : s.Bounded) (a : Nat) (x : HeapObject E) :
    (s.put a x).2.Bounded := by
  intro b hb
  rw [put_next] at hb
  by_cases ht : s.ty a = some x.1
  · have hba : b ≠ a := by
      intro h
      subst b
      have hn : s.get a = none := hs a hb
      simp only [HeapView.ty, hn, Option.map_none, reduceCtorEq] at ht
    rw [put_other s a b x hba]
    exact hs b hb
  · rw [put_failure s a x ht]
    exact hs b hb

theorem put_ty (s : HeapView E) (a b : Nat) (x : HeapObject E) :
    (s.put a x).2.ty b = s.ty b := by
  by_cases ht : s.ty a = some x.1
  · by_cases hb : b = a
    · subst b
      change ((s.put a x).2.get a).map Sigma.fst = s.ty a
      rw [put_get s a x ht]
      exact ht.symm
    · change ((s.put a x).2.get b).map Sigma.fst = (s.get b).map Sigma.fst
      rw [put_other s a b x hb]
  · rw [put_failure s a x ht]

theorem ty_original (s : Source.Heap E.layout) (a : Nat) :
    (HeapView.ofHeap s).ty a = s.ty a := by
  change ((s.get a).map _).map Sigma.fst = (s.get a).map Sigma.fst
  cases h : s.get a with
  | none => rfl
  | some x => cases x; rfl

/-- Successful original writes agree pointwise, without equating representations. -/
theorem put_original_get (s : Source.Heap E.layout) (a b : Nat)
    (x : Σ τ, Source.Data E.layout τ) (h : s.ty a = some x.1) :
    ((HeapView.ofHeap s).put a ⟨x.1, embedData x.2⟩).2.get b =
      ((s.write a x.2 h).get b).map (fun ⟨τ, d⟩ => ⟨τ, embedData d⟩) := by
  have ht : (HeapView.ofHeap s).ty a = some x.1 := by rw [ty_original]; exact h
  by_cases hb : b = a
  · subst b
    rw [put_get _ _ _ ht, Source.Heap.write_get]
    rfl
  · rw [put_other _ _ _ _ hb, Source.Heap.write_other _ hb]
    rfl

/-- Reachability for heap-local operations only; no call-space ownership claim. -/
inductive HeapReachable : HeapView E → Prop where
  | original (s : Source.Heap E.layout) : HeapReachable (.ofHeap s)
  | alloc {s} : HeapReachable s → (x : HeapObject E) → HeapReachable (s.alloc x).1
  | put {s} : HeapReachable s → (a : Nat) → (x : HeapObject E) →
      HeapReachable (s.put a x).2

theorem reachable_bounded {s : HeapView E} (h : HeapReachable s) : s.Bounded := by
  induction h with
  | original s => exact bounded_ofHeap s
  | alloc _ x ih => exact bounded_alloc _ ih x
  | put _ a x ih => exact bounded_put _ ih a x

theorem reachable_alloc_fresh {s : HeapView E} (h : HeapReachable s) (x : HeapObject E) :
    s.get (s.alloc x).2 = none := reachable_bounded h s.next (Nat.le_refl _)

/-- Allocation agrees pointwise with Source on an original heap and object. -/
theorem alloc_original_get (s : Source.Heap E.layout) (x : Σ τ, Source.Data E.layout τ)
    (a : Nat) :
    ((HeapView.ofHeap s).alloc ⟨x.1, embedData x.2⟩).1.get a =
      ((s.alloc x).1.get a).map (fun ⟨τ, d⟩ => ⟨τ, embedData d⟩) := by
  by_cases h : a = s.next
  · subst a
    calc
      _ = some ⟨x.1, embedData x.2⟩ := alloc_get _ _
      _ = _ := by
        simp only [Source.Heap.alloc, Source.Heap.get, ite_true, Option.map_some]
  · rw [alloc_other _ _ a h]
    simp only [HeapView.ofHeap, heap_original, Source.Heap.alloc, Source.Heap.get,
      if_neg h]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
