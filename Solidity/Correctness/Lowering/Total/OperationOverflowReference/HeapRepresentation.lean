import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation

/-! Ordinary effective-heap correspondence. This local helper relation does not
restrict the pending-value reference domain or supply parent annotation association. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

inductive HeapLookupRep : Option (HeapObject E) →
    Option (Σ τ, Source.Data E.layout τ) → Prop where
  | none : HeapLookupRep none none
  | some {τ} {x : SData E.layout τ} {y : Source.Data E.layout τ}
      (h : DataRep E.layout x y) : HeapLookupRep (some ⟨τ, x⟩) (some ⟨τ, y⟩)

theorem heapLookupRep_ty {x : Option (HeapObject E)}
    {y : Option (Σ τ, Source.Data E.layout τ)} (h : HeapLookupRep x y) :
    x.map Sigma.fst = y.map Sigma.fst := by cases h <;> rfl

structure HeapRep (s : HeapView E) (t : Source.Heap E.layout) : Prop where
  next : s.next = t.next
  get : ∀ a, HeapLookupRep (s.get a) (t.get a)

theorem heapRep_original (t : Source.Heap E.layout) : HeapRep (HeapView.ofHeap t) t := by
  refine ⟨rfl, ?_⟩
  intro a
  change HeapLookupRep ((t.get a).map _) (t.get a)
  cases t.get a with
  | none => exact .none
  | some x => cases x; exact .some (dataRep_embed _)

theorem heapRep_ty {s : HeapView E} {t : Source.Heap E.layout}
    (h : HeapRep s t) (a : Nat) : s.ty a = t.ty a := heapLookupRep_ty (h.get a)

/-- A successful put relates the complete effective heaps, including all other addresses. -/
theorem heapRep_put {s : HeapView E} {t : Source.Heap E.layout} (h : HeapRep s t)
    (a : Nat) (x : SData E.layout τ) (y : Source.Data E.layout τ)
    (hxy : DataRep E.layout x y) (ht : t.ty a = some τ) :
    HeapRep (s.put a ⟨τ, x⟩).2 (t.write a y ht) := by
  have hs : s.ty a = some τ := (heapRep_ty h a).trans ht
  refine ⟨(put_next _ _ _).trans h.next, ?_⟩
  intro b
  by_cases hb : b = a
  · subst b
    rw [put_get _ _ _ hs, Source.Heap.write_get]
    exact .some hxy
  · rw [put_other _ _ _ _ hb, Source.Heap.write_other _ hb]
    exact h.get b

/-- Allocation returns the same address and related complete effective heaps. -/
theorem heapRep_alloc {s : HeapView E} {t : Source.Heap E.layout} (h : HeapRep s t)
    (x : SData E.layout τ) (y : Source.Data E.layout τ) (hxy : DataRep E.layout x y) :
    (s.alloc ⟨τ, x⟩).2 = (t.alloc ⟨τ, y⟩).2 ∧
      HeapRep (s.alloc ⟨τ, x⟩).1 (t.alloc ⟨τ, y⟩).1 := by
  refine ⟨h.next, ⟨congrArg (· + 1) h.next, ?_⟩⟩
  intro a
  by_cases ha : a = s.next
  · subst a
    rw [show (s.alloc ⟨τ, x⟩).1.get s.next = some ⟨τ, x⟩ from alloc_get _ _]
    rw [h.next, show (t.alloc ⟨τ, y⟩).1.get t.next = some ⟨τ, y⟩ from Source.Heap.alloc_get _ _]
    exact .some hxy
  · rw [alloc_other _ _ _ ha, Source.Heap.alloc_other _ _ (by
      change a ≠ t.next
      rw [← h.next]
      exact ha)]
    exact h.get a

/-- Exact execution of the original primitive, with every non-heap field retained. -/
theorem source_heapPut_run (s : Source.EMState E Γ) (a : Nat)
    (y : Source.Data E.layout τ) :
    (Source.heapPut a ⟨τ, y⟩).run s =
      if ht : s.2.heap.ty a = some τ then
        (.ok (), (s.1, { s.2 with heap := s.2.heap.write a y ht }))
      else (.error (.stuck "memory write type"), s) := by
  unfold Source.heapPut
  rw [Source.Hoare.run_bind]
  change ((if ht : s.2.heap.ty a = some τ then
    Source.EM.setSt { s.2 with heap := s.2.heap.write a y ht }
    else Source.EM.halt (.stuck "memory write type")).run s) = _
  split <;> rfl

/-- Actual original execution and staged put agree on success and failure. The
ordinary heap relation is a local compatibility hypothesis, not a parent premise. -/
theorem heapRep_heapPut_run (s : Source.EMState E Γ) (v : HeapView E)
    (h : HeapRep v s.2.heap) (a : Nat) (x : SData E.layout τ)
    (y : Source.Data E.layout τ) (hxy : DataRep E.layout x y) :
    let reached := (Source.heapPut a ⟨τ, y⟩).run s
    (v.put a ⟨τ, x⟩).1 = reached.1 ∧
      HeapRep (v.put a ⟨τ, x⟩).2 reached.2.2.heap ∧
      reached.2 = (s.1, { s.2 with heap := reached.2.2.heap }) := by
  dsimp only
  rw [source_heapPut_run]
  split <;> rename_i ht
  · have hs : v.ty a = some τ := (heapRep_ty h a).trans ht
    exact ⟨congrArg Prod.fst (put_success _ _ _ hs), heapRep_put h a x y hxy ht, rfl⟩
  · have hs : v.ty a ≠ some τ := by rw [heapRep_ty h a]; exact ht
    rw [put_failure _ _ _ hs]
    exact ⟨rfl, h, rfl⟩

/-- Allocation executes once and changes only the original heap. -/
theorem source_alloc_run (s : Source.EMState E Γ) (y : Source.Data E.layout τ) :
    (Source.alloc y).run s =
      (.ok (s.2.heap.alloc ⟨τ, y⟩).2, (s.1, { s.2 with heap := (s.2.heap.alloc ⟨τ, y⟩).1 })) := rfl

/-- Actual Source allocation and staged allocation return the same fresh address. -/
theorem heapRep_alloc_run (s : Source.EMState E Γ) (v : HeapView E)
    (h : HeapRep v s.2.heap) (x : SData E.layout τ)
    (y : Source.Data E.layout τ) (hxy : DataRep E.layout x y) :
    let reached := (Source.alloc y).run s
    .ok (v.alloc ⟨τ, x⟩).2 = reached.1 ∧
      HeapRep (v.alloc ⟨τ, x⟩).1 reached.2.2.heap ∧
      reached.2 = (s.1, { s.2 with heap := reached.2.2.heap }) := by
  dsimp only
  rw [source_alloc_run]
  exact ⟨congrArg Except.ok (heapRep_alloc h x y hxy).1, (heapRep_alloc h x y hxy).2, rfl⟩

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
