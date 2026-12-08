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

/-- Install an already reached heap at the active identity; no operand evaluation. -/
def HeapSpaces.replaceActive (s : HeapSpaces E) (heap : HeapView E) : HeapSpaces E :=
  { s with heaps := (s.active, heap) :: s.heaps }

/-- Outer absence is an invalid registry lookup, not a Source error or annotation refusal. -/
def HeapSpaces.allocActive (s : HeapSpaces E) (x : HeapObject E) :
    Option (Nat × HeapSpaces E) :=
  match s.get s.active with
  | none => none
  | some heap =>
      let reached := heap.alloc x
      some (reached.2, s.replaceActive reached.1)

/-- A failed heap write retains the complete registry, including its shadow history. -/
def HeapSpaces.putActive (s : HeapSpaces E) (a : Nat) (x : HeapObject E) :
    Option (Source.R Unit × HeapSpaces E) :=
  match s.get s.active with
  | none => none
  | some heap =>
      let reached := heap.put a x
      match reached.1 with
      | .ok _ => some (.ok (), s.replaceActive reached.2)
      | .error err => some (.error err, s)

theorem replace_active (s : HeapSpaces E) (heap : HeapView E) :
    (s.replaceActive heap).get s.active = some heap := by
  simp only [HeapSpaces.replaceActive, HeapSpaces.get, lookupSpace, ite_true]

theorem replace_other (s : HeapSpaces E) (heap : HeapView E) (id : Nat)
    (h : id ≠ s.active) : (s.replaceActive heap).get id = s.get id := by
  simp only [HeapSpaces.replaceActive, HeapSpaces.get, lookupSpace, if_neg (Ne.symm h)]

theorem replace_ids (s : HeapSpaces E) (heap : HeapView E) :
    (s.replaceActive heap).active = s.active ∧ (s.replaceActive heap).next = s.next :=
  ⟨rfl, rfl⟩

theorem active_bound (s : HeapSpaces E) (heap : HeapView E) (h : s.get s.active = some heap)
    (hb : s.Bounded) : s.active < s.next := by
  by_cases ha : s.active < s.next
  · exact ha
  · have hz : s.get s.active = none := by
      apply lookupSpace_absent
      intro entry he
      have hk : entry.1 < s.next := hb entry he
      omega
    rw [h] at hz
    cases hz

theorem replace_bounded (s : HeapSpaces E) (heap : HeapView E) (hb : s.Bounded)
    (ha : s.active < s.next) : (s.replaceActive heap).Bounded := by
  intro entry he
  simp only [HeapSpaces.replaceActive, List.mem_cons] at he
  rcases he with he | he
  · subst entry
    exact ha
  · exact hb entry he

theorem restore_replace (s : HeapSpaces E) (heap : HeapView E) (saved : Nat) :
    (s.replaceActive heap).restoreSpace saved = s.restoreSpace saved := by
  simp only [HeapSpaces.replaceActive, HeapSpaces.restoreSpace, List.filter_cons,
    bne_self_eq_false, Bool.false_eq_true, if_false]

theorem restore_reached_child (s : HeapSpaces E) (heap : HeapView E) (hb : s.Bounded) :
    ((s.installEmpty).1.replaceActive heap).restoreSpace (s.installEmpty).2 =
      { s with next := s.next + 1 } := by
  rw [restore_replace, restore_install s hb]

theorem allocActive_run (s : HeapSpaces E) (heap : HeapView E) (x : HeapObject E)
    (h : s.get s.active = some heap) :
    s.allocActive x = some ((heap.alloc x).2, s.replaceActive (heap.alloc x).1) := by
  simp only [HeapSpaces.allocActive, h]

theorem allocActive_absent (s : HeapSpaces E) (x : HeapObject E)
    (h : s.get s.active = none) : s.allocActive x = none := by
  simp only [HeapSpaces.allocActive, h]

theorem putActive_success (s : HeapSpaces E) (heap : HeapView E) (a : Nat)
    (x : HeapObject E) (h : s.get s.active = some heap) (ht : heap.ty a = some x.1) :
    s.putActive a x = some (.ok (),
      s.replaceActive { heap with objects := (a, x) :: heap.objects }) := by
  simp only [HeapSpaces.putActive, h, put_success heap a x ht]

theorem putActive_failure (s : HeapSpaces E) (heap : HeapView E) (a : Nat)
    (x : HeapObject E) (h : s.get s.active = some heap) (ht : heap.ty a ≠ some x.1) :
    s.putActive a x = some (.error (.stuck "memory write type"), s) := by
  simp only [HeapSpaces.putActive, h, put_failure heap a x ht]

theorem putActive_absent (s : HeapSpaces E) (a : Nat) (x : HeapObject E)
    (h : s.get s.active = none) : s.putActive a x = none := by
  simp only [HeapSpaces.putActive, h]

/-- Registry invariants for every returned allocation; heap-local bounds remain separate. -/
theorem allocActive_state (s t : HeapSpaces E) (x : HeapObject E) (a : Nat)
    (hb : s.Bounded) (hr : s.allocActive x = some (a, t)) :
    t.active = s.active ∧ t.next = s.next ∧ t.Bounded ∧
      ∀ id, id ≠ s.active → t.get id = s.get id := by
  cases hg : s.get s.active with
  | none => simp only [HeapSpaces.allocActive, hg, reduceCtorEq] at hr
  | some heap =>
    rw [allocActive_run s heap x hg] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, replace_bounded s _ hb (active_bound s heap hg hb),
      fun id h => replace_other s _ id h⟩

/-- Both successful and failed writes retain space identities and every other lookup. -/
theorem putActive_state (s t : HeapSpaces E) (x : HeapObject E) (a : Nat)
    (r : Source.R Unit) (hb : s.Bounded) (hr : s.putActive a x = some (r, t)) :
    t.active = s.active ∧ t.next = s.next ∧ t.Bounded ∧
      ∀ id, id ≠ s.active → t.get id = s.get id := by
  cases hg : s.get s.active with
  | none => simp only [HeapSpaces.putActive, hg, reduceCtorEq] at hr
  | some heap =>
    by_cases ht : heap.ty a = some x.1
    · rw [putActive_success s heap a x hg ht] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, replace_bounded s _ hb (active_bound s heap hg hb),
        fun id h => replace_other s _ id h⟩
    · rw [putActive_failure s heap a x hg ht] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, hb, fun _ _ => rfl⟩

/-- Local scope invariant, to be derived by the eventual evaluator rather than assumed by a parent. -/
structure SpaceWellFormed (s : HeapSpaces E) (stack : List Nat) : Prop where
  bounded : s.Bounded
  distinct : (s.active :: stack).Nodup
  live : ∀ id ∈ s.active :: stack, ∃ heap, s.get id = some heap ∧ HeapReachable heap

theorem space_original_wf (heap : Source.Heap E.layout) :
    SpaceWellFormed (HeapSpaces.ofHeap heap) [] := by
  refine ⟨spaces_original_bounded heap, ?_, ?_⟩
  · simp only [List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_self]
  · intro id hi
    simp only [HeapSpaces.ofHeap, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst id
    exact ⟨.ofHeap heap, spaces_original heap, .original heap⟩

theorem space_replace_wf {s : HeapSpaces E} {stack : List Nat}
    (h : SpaceWellFormed s stack) (heap : HeapView E) (hh : HeapReachable heap) :
    SpaceWellFormed (s.replaceActive heap) stack := by
  obtain ⟨old, ho, _⟩ := h.live s.active (List.mem_cons_self ..)
  refine ⟨replace_bounded s heap h.bounded (active_bound s old ho h.bounded), h.distinct, ?_⟩
  intro id hi
  by_cases ha : id = s.active
  · subst id
    exact ⟨heap, replace_active s heap, hh⟩
  · obtain ⟨other, hg, hr⟩ := h.live id hi
    exact ⟨other, (replace_other s heap id ha).trans hg, hr⟩

theorem space_enter_wf {s : HeapSpaces E} {stack : List Nat}
    (h : SpaceWellFormed s stack) :
    SpaceWellFormed (s.installEmpty).1 (s.active :: stack) := by
  have fresh : ∀ id ∈ s.active :: stack, id ≠ s.next := by
    intro id hi he
    obtain ⟨heap, hg, _⟩ := h.live id hi
    subst id
    rw [install_fresh s h.bounded] at hg
    cases hg
  refine ⟨install_bounded s h.bounded, ?_, ?_⟩
  · change (s.next :: s.active :: stack).Nodup
    exact List.nodup_cons.mpr ⟨fun hm => fresh s.next hm rfl, h.distinct⟩
  · intro id hi
    change id ∈ s.next :: s.active :: stack at hi
    rcases List.mem_cons.mp hi with he | hm
    · subst id
      exact ⟨.ofHeap Source.Heap.empty, (install_exact s).2.2.2, .original _⟩
    · obtain ⟨heap, hg, hr⟩ := h.live id hm
      exact ⟨heap, (install_other s id (fresh id hm)).trans hg, hr⟩

theorem space_leave_wf {s : HeapSpaces E} {saved : Nat} {stack : List Nat}
    (h : SpaceWellFormed s (saved :: stack)) :
    SpaceWellFormed (s.restoreSpace saved) stack := by
  have hd : s.active ∉ saved :: stack ∧ (saved :: stack).Nodup :=
    List.nodup_cons.mp h.distinct
  refine ⟨restore_bounded s h.bounded saved, hd.2, ?_⟩
  intro id hi
  have hm : id ∈ saved :: stack := hi
  have hn : id ≠ s.active := by
    intro he
    subst id
    exact hd.1 hm
  obtain ⟨heap, hg, hr⟩ := h.live id (List.mem_cons_of_mem _ hm)
  exact ⟨heap, (restore_other s saved id hn).trans hg, hr⟩

/-- Concrete local transitions only; full evaluator reachability remains a separate proof. -/
inductive HeapSpaceReachable : HeapSpaces E → List Nat → Prop where
  | original (heap : Source.Heap E.layout) : HeapSpaceReachable (.ofHeap heap) []
  | alloc {s t stack a} : HeapSpaceReachable s stack → (x : HeapObject E) →
      s.allocActive x = some (a, t) → HeapSpaceReachable t stack
  | put {s t stack a r} : HeapSpaceReachable s stack → (x : HeapObject E) →
      s.putActive a x = some (r, t) → HeapSpaceReachable t stack
  | enter {s stack} : HeapSpaceReachable s stack →
      HeapSpaceReachable (s.installEmpty).1 (s.active :: stack)
  | leave {s saved stack} : HeapSpaceReachable s (saved :: stack) →
      HeapSpaceReachable (s.restoreSpace saved) stack

theorem space_reachable_wf {s : HeapSpaces E} {stack : List Nat}
    (h : HeapSpaceReachable s stack) : SpaceWellFormed s stack := by
  induction h with
  | original heap => exact space_original_wf heap
  | @alloc s t stack a _ x hr ih =>
    obtain ⟨heap, hg, hh⟩ := ih.live s.active (List.mem_cons_self ..)
    rw [allocActive_run s heap x hg] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact space_replace_wf ih _ (.alloc hh x)
  | @put s t stack a r _ x hr ih =>
    obtain ⟨heap, hg, hh⟩ := ih.live s.active (List.mem_cons_self ..)
    by_cases ht : heap.ty a = some x.1
    · rw [putActive_success s heap a x hg ht] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      have hp : HeapReachable { heap with objects := (a, x) :: heap.objects } := by
        have hp' : HeapReachable (heap.put a x).2 := .put hh a x
        rw [put_success heap a x ht] at hp'
        exact hp'
      exact space_replace_wf ih _ hp
    · rw [putActive_failure s heap a x hg ht] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      exact ih
  | enter _ ih => exact space_enter_wf ih
  | leave _ ih => exact space_leave_wf ih

theorem space_reachable_active {s : HeapSpaces E} {stack : List Nat}
    (h : HeapSpaceReachable s stack) :
    ∃ heap, s.get s.active = some heap ∧ HeapReachable heap ∧ heap.Bounded := by
  obtain ⟨heap, hg, hh⟩ := (space_reachable_wf h).live s.active (List.mem_cons_self ..)
  exact ⟨heap, hg, hh, reachable_bounded hh⟩

theorem space_reachable_operations {s : HeapSpaces E} {stack : List Nat}
    (h : HeapSpaceReachable s stack) (a : Nat) (x : HeapObject E) :
    s.allocActive x ≠ none ∧ s.putActive a x ≠ none := by
  obtain ⟨heap, hg, _, _⟩ := space_reachable_active h
  refine ⟨?_, ?_⟩
  · rw [allocActive_run s heap x hg]
    exact Option.noConfusion
  · by_cases ht : heap.ty a = some x.1
    · rw [putActive_success s heap a x hg ht]
      exact Option.noConfusion
    · rw [putActive_failure s heap a x hg ht]
      exact Option.noConfusion

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
