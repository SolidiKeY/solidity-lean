import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapUpdates

/-! Heap-space registry metadata; no call dispatch or arbitrary-token validity claim. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

structure HeapSpaces (E : Source.Env) where
  heaps : List (Nat × HeapView E)
  active : Nat
  next : Nat

def HeapSpaces.ofHeap (s : Source.Heap E.layout) : HeapSpaces E :=
  ⟨[(0, .ofHeap s)], 0, 1⟩

def lookupSpace (id : Nat) : List (Nat × HeapView E) → Option (HeapView E)
  | [] => none
  | (key, value) :: rest => if key = id then some value else lookupSpace id rest

def HeapSpaces.get (s : HeapSpaces E) (id : Nat) : Option (HeapView E) :=
  lookupSpace id s.heaps

def HeapSpaces.installEmpty (s : HeapSpaces E) : HeapSpaces E × Nat :=
  (⟨(s.next, .ofHeap Source.Heap.empty) :: s.heaps, s.next, s.next + 1⟩, s.active)

/-- The caller must derive that saved is its reached predecessor token, not assume it. -/
def HeapSpaces.restoreSpace (s : HeapSpaces E) (saved : Nat) : HeapSpaces E :=
  { s with heaps := s.heaps.filter (fun entry => entry.1 != s.active), active := saved }

/-- Bounds registry keys only; active/saved-token validity is a separate obligation. -/
def HeapSpaces.Bounded (s : HeapSpaces E) : Prop :=
  ∀ entry ∈ s.heaps, entry.1 < s.next

theorem spaces_original (s : Source.Heap E.layout) :
    (HeapSpaces.ofHeap s).get 0 = some (.ofHeap s) := rfl

theorem spaces_original_bounded (s : Source.Heap E.layout) : (HeapSpaces.ofHeap s).Bounded := by
  intro entry h
  simp only [HeapSpaces.ofHeap, List.mem_cons, List.not_mem_nil, or_false] at h
  subst entry
  exact Nat.zero_lt_one

theorem install_exact (s : HeapSpaces E) :
    (s.installEmpty).1.active = s.next ∧ (s.installEmpty).1.next = s.next + 1 ∧
      (s.installEmpty).2 = s.active ∧
      (s.installEmpty).1.get s.next = some (.ofHeap Source.Heap.empty) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [HeapSpaces.installEmpty, HeapSpaces.get, lookupSpace, ite_true]

theorem install_other (s : HeapSpaces E) (id : Nat) (h : id ≠ s.next) :
    (s.installEmpty).1.get id = s.get id := by
  simp only [HeapSpaces.installEmpty, HeapSpaces.get, lookupSpace, if_neg (Ne.symm h)]

theorem install_bounded (s : HeapSpaces E) (h : s.Bounded) : (s.installEmpty).1.Bounded := by
  intro entry he
  simp only [HeapSpaces.installEmpty, List.mem_cons] at he
  rcases he with he | he
  · subst entry
    exact Nat.lt_succ_self _
  · have hb : entry.1 < s.next := h entry he
    exact Nat.lt_trans hb (Nat.lt_succ_self _)

theorem restore_next (s : HeapSpaces E) (saved : Nat) :
    (s.restoreSpace saved).next = s.next := rfl

theorem restore_active (s : HeapSpaces E) (saved : Nat) :
    (s.restoreSpace saved).active = saved := rfl

theorem restore_bounded (s : HeapSpaces E) (h : s.Bounded) (saved : Nat) :
    (s.restoreSpace saved).Bounded := by
  intro entry he
  have hm : entry ∈ s.heaps := (List.mem_filter.mp he).1
  exact h entry hm

theorem lookupSpace_absent (heaps : List (Nat × HeapView E)) (id : Nat)
    (h : ∀ entry ∈ heaps, entry.1 ≠ id) : lookupSpace id heaps = none := by
  induction heaps with
  | nil => rfl
  | cons entry rest ih =>
    have hn : entry.1 ≠ id := h entry (List.mem_cons_self ..)
    have hr : ∀ e ∈ rest, e.1 ≠ id := fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [lookupSpace, if_neg hn, ih hr]

theorem install_fresh (s : HeapSpaces E) (h : s.Bounded) : s.get s.next = none := by
  apply lookupSpace_absent
  intro entry he
  exact Nat.ne_of_lt (h entry he)

/-- Installation followed by its matching restoration retains all prior heaps and advances the ID. -/
theorem restore_install (s : HeapSpaces E) (h : s.Bounded) :
    (s.installEmpty).1.restoreSpace (s.installEmpty).2 = { s with next := s.next + 1 } := by
  have hf : s.heaps.filter (fun entry => entry.1 != s.next) = s.heaps := by
    apply List.filter_eq_self.mpr
    intro entry he
    exact bne_iff_ne.mpr (Nat.ne_of_lt (h entry he))
  simp only [HeapSpaces.installEmpty, HeapSpaces.restoreSpace, List.filter_cons,
    bne_self_eq_false, Bool.false_eq_true, if_false, hf]

theorem lookupSpace_filter_other (heaps : List (Nat × HeapView E)) (id removed : Nat)
    (h : id ≠ removed) :
    lookupSpace id (heaps.filter (fun entry => entry.1 != removed)) = lookupSpace id heaps := by
  induction heaps with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, value⟩
    by_cases hr : key = removed
    · subst key
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, if_false,
        lookupSpace, if_neg (Ne.symm h), ih]
    · have hb : (key != removed) = true := bne_iff_ne.mpr hr
      simp only [List.filter_cons, hb, if_true, lookupSpace]
      split <;> simp only [ih]

theorem restore_other (s : HeapSpaces E) (saved id : Nat) (h : id ≠ s.active) :
    (s.restoreSpace saved).get id = s.get id :=
  lookupSpace_filter_other s.heaps id s.active h

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
