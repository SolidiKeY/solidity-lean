import Solidity.Correctness.Lowering.Total.OperationOverflowReference.AggregateProjection
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation

/-! Project effective typed heap objects without forgetting visible pending data. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env}

private abbrev OrdinaryObject (E : Source.Env) := Σ τ, Source.Data E.layout τ

private def projectHeapCell : Option (HeapObject E) → Option (Option (OrdinaryObject E))
  | none => some none
  | some ⟨τ, value⟩ => (projectData value).map fun ordinary => some ⟨τ, ordinary⟩

private theorem projectHeapCell_exact (staged : Option (HeapObject E))
    (ordinary : Option (OrdinaryObject E)) :
    projectHeapCell staged = some ordinary ↔ HeapLookupRep staged ordinary := by
  constructor
  · intro projected
    cases staged with
    | none =>
      have equal : none = ordinary := Option.some.inj projected
      subst ordinary
      exact .none
    | some value =>
      obtain ⟨τ, data⟩ := value
      cases hd : projectData data with
      | none => simp [projectHeapCell, hd] at projected
      | some found =>
        have equal : some ⟨τ, found⟩ = ordinary := Option.some.inj (by
          simpa only [projectHeapCell, hd, Option.map_some] using projected)
        subst ordinary
        exact .some ((projectData_iff data found).mp hd)
  · intro related
    cases related with
    | none => rfl
    | some h => simp only [projectHeapCell, (projectData_iff _ _).mpr h, Option.map_some]

private theorem absentOverlay (a : Nat) (objects : List (Nat × HeapObject E))
    (absent : a ∉ objects.map Prod.fst) : lookupObject a objects = none := by
  induction objects with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨address, value⟩ := entry
    have different : address ≠ a := by
      intro equal
      subst address
      exact absent (by simp)
    rw [lookupObject_other a address different]
    exact ih (fun inTail => absent (by simp [inTail]))

private def heapCellValid (s : HeapView E) (a : Nat) : Bool :=
  if a < s.next then (projectHeapCell (s.get a)).isSome else (s.get a).isNone

/-- Outside the overlay addresses, boundedness only needs checking where the
backing heap could still have an object above the staged allocation counter. -/
private def heapCheckAddresses (s : HeapView E) : List Nat :=
  s.objects.map Prod.fst ++ List.range' s.next (s.base.next - s.next)

private theorem heapChecks_exact (s : HeapView E) :
    (heapCheckAddresses s).all (heapCellValid s) = true ↔ ∀ a, heapCellValid s a = true := by
  constructor
  · intro checked a
    by_cases included : a ∈ heapCheckAddresses s
    · exact (List.all_eq_true.mp checked) a included
    · have absent : a ∉ s.objects.map Prod.fst :=
        fun present => included (List.mem_append.mpr (.inl present))
      have notInBackingTail : a ∉ List.range' s.next (s.base.next - s.next) :=
        fun present => included (List.mem_append.mpr (.inr present))
      have readBack : s.get a = (s.base.get a).map (fun ⟨τ, d⟩ => ⟨τ, embedData d⟩) := by
        simp only [HeapView.get, absentOverlay a s.objects absent]
      by_cases within : a < s.next
      · have related : HeapLookupRep (s.get a) (s.base.get a) := by
          rw [readBack]
          exact (heapRep_original s.base).get a
        simp only [heapCellValid, if_pos within, (projectHeapCell_exact _ _).mpr related,
          Option.isSome_some]
      · have beyondBase : s.base.next ≤ a := by
          rw [List.mem_range'_1] at notInBackingTail
          omega
        have empty : s.base.get a = none := s.base.bounded a beyondBase
        rw [heapCellValid, if_neg within, readBack, empty]
        rfl
  · intro every
    exact List.all_eq_true.mpr (fun a _ => every a)

private def buildOrdinaryHeap (s : HeapView E) : Source.Heap E.layout where
  next := s.next
  cells a := if a < s.next then (projectHeapCell (s.get a)).getD none else none
  bounded a beyond := by simp only [if_neg (Nat.not_lt_of_ge beyond)]

/-- Both effective contents and the exact allocation counter must fit an ordinary heap. -/
def projectHeap (s : HeapView E) : Option (Source.Heap E.layout) :=
  if (heapCheckAddresses s).all (heapCellValid s) then some (buildOrdinaryHeap s) else none

private theorem heap_ext {a b : Source.Heap D} (next : a.next = b.next)
    (cells : ∀ i, a.get i = b.get i) : a = b := by
  cases a with
  | mk left allocation boundLeft =>
    cases b with
    | mk right allocation' boundRight =>
      cases next
      have equal : left = right := funext cells
      cases equal
      rfl

private theorem heapChecks_of_rep {s : HeapView E} {t : Source.Heap E.layout} (related : HeapRep s t)
    (a : Nat) : heapCellValid s a = true := by
  by_cases within : a < s.next
  · simp only [heapCellValid, if_pos within, (projectHeapCell_exact _ _).mpr (related.get a),
      Option.isSome_some]
  · have beyond : t.next ≤ a := by rw [← related.next]; omega
    have relatedCell := related.get a
    have empty : t.get a = none := t.bounded a beyond
    rw [empty] at relatedCell
    cases hs : s.get a with
    | none => simp [heapCellValid, within, hs]
    | some x => rw [hs] at relatedCell; cases relatedCell

private theorem buildOrdinaryHeap_spec (s : HeapView E) (ready : ∀ a, heapCellValid s a = true) :
    HeapRep s (buildOrdinaryHeap s) := by
  refine ⟨rfl, fun a => ?_⟩
  have here := ready a
  by_cases within : a < s.next
  · apply (projectHeapCell_exact _ _).mp
    cases candidate : projectHeapCell (s.get a) with
    | none => simp [heapCellValid, within, candidate] at here
    | some found => simp [buildOrdinaryHeap, Source.Heap.get, within, candidate]
  · cases hs : s.get a with
    | none => simpa [buildOrdinaryHeap, Source.Heap.get, within, hs] using
        (HeapLookupRep.none (E := E))
    | some x => simp [heapCellValid, within, hs] at here

theorem projectHeap_exact (s : HeapView E) (t : Source.Heap E.layout) :
    projectHeap s = some t ↔ HeapRep s t := by
  constructor
  · intro projected
    by_cases ready : (heapCheckAddresses s).all (heapCellValid s) = true
    · have equal : buildOrdinaryHeap s = t := Option.some.inj (by
        simpa [projectHeap, ready] using projected)
      subst t
      exact buildOrdinaryHeap_spec s ((heapChecks_exact s).mp ready)
    · simp [projectHeap, ready] at projected
  · intro related
    have ready := heapChecks_of_rep related
    rw [projectHeap, if_pos ((heapChecks_exact s).mpr ready)]
    apply congrArg some
    refine heap_ext related.next (fun a => ?_)
    have left := (projectHeapCell_exact _ _).mpr ((buildOrdinaryHeap_spec s ready).get a)
    have right := (projectHeapCell_exact _ _).mpr (related.get a)
    exact Option.some.inj (left.symm.trans right)

theorem projectHeap_embed (heap : Source.Heap E.layout) :
    projectHeap (HeapView.ofHeap heap) = some heap :=
  (projectHeap_exact _ _).mpr (heapRep_original heap)

/-- A visible object that fails projection prevents the entire heap from projecting. -/
theorem projectHeap_missing (s : HeapView E) (a : Nat) (τ : Source.STy)
    (data : SData E.layout τ) (visible : s.get a = some ⟨τ, data⟩)
    (missing : projectData data = none) : projectHeap s = none := by
  cases projected : projectHeap s with
  | none => rfl
  | some ordinary =>
    have exactCell := (projectHeapCell_exact _ _).mpr ((projectHeap_exact s ordinary).mp projected |>.get a)
    simp [visible, projectHeapCell, missing] at exactCell

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
