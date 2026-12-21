import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapSpaces
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryReads

/-!
# Active heap-space writes and reads

Lift ordinary heap-local write/read correspondence through the active heap-space
registry, retaining inactive spaces, allocation indices and the saved caller.
-/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.ActiveMemorySequence

variable {E : Source.Env}

def finishWrite (spaces : HeapSpaces E) (written : Source.R Unit × HeapView E) : HeapSpaces E :=
  match written.1 with
  | .error _ => spaces
  | .ok _ => spaces.replaceActive written.2

def readAfterWrite (written : Source.R Unit × HeapView E) (b j : Nat) (ρ : Source.STy) :
    Source.R (SVal E.layout ρ) :=
  match written.1 with
  | .error err => .error err
  | .ok _ => written.2.element b j ρ

/-- Absence of the active heap remains an outer registry failure. A Source write error
    short-circuits the read and retains the original registry, including its history. -/
def writeReadActive (spaces : HeapSpaces E) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy) :
    Option (Source.R (SVal E.layout ρ) × HeapSpaces E) :=
  match spaces.get spaces.active with
  | none => none
  | some heap =>
    let written := heap.setElement a i v
    some (readAfterWrite written b j ρ, finishWrite spaces written)

theorem writeReadActive_absent (spaces : HeapSpaces E) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy) (missing : spaces.get spaces.active = none) :
    writeReadActive spaces a i b j v ρ = none := by
  simp only [writeReadActive, missing]

theorem write_keeps_registry {spaces : HeapSpaces E} {stack : List Nat} {heap : HeapView E}
    (track : HeapSpaceReachable spaces stack) (active : spaces.get spaces.active = some heap)
    (a i : Nat) (v : SVal E.layout τ) :
    let written := heap.setElement a i v
    let next := finishWrite spaces written
    next.active = spaces.active ∧ next.next = spaces.next ∧
      next.get next.active = some written.2 ∧ HeapSpaceReachable next stack ∧
      ∀ id, id ≠ spaces.active → next.get id = spaces.get id := by
  dsimp only
  cases found : heap.get a with
  | none =>
    rw [setElement_missing heap a i v found]
    exact ⟨rfl, rfl, active, track, fun _ _ => rfl⟩
  | some object =>
    rcases object with ⟨σ, data⟩
    cases updated : data.setElement i v with
    | error err =>
      rw [setElement_failure heap a i v data found updated]
      exact ⟨rfl, rfl, active, track, fun _ _ => rfl⟩
    | ok value =>
      rw [setElement_success heap a i v data value found updated]
      have typed : heap.ty a = some σ := by
        simp only [HeapView.ty, found, Option.map_some]
      have step := putActive_success spaces heap a ⟨σ, value⟩ active typed
      exact ⟨rfl, rfl, replace_active spaces _, .put track ⟨σ, value⟩ step,
        fun id h => replace_other spaces _ id h⟩

/-- The active-space result is driven by actual execution on the reached heap.
    The local representation relation ties that heap to the full input Source state. -/
theorem writeReadActive_source {spaces : HeapSpaces E} {stack : List Nat} {heap : HeapView E}
    (initial : Source.EMState E Γ) (track : HeapSpaceReachable spaces stack)
    (active : spaces.get spaces.active = some heap) (related : HeapRep heap initial.2.heap)
    (a i b j : Nat) (v : SVal E.layout τ) (w : Source.Val E.layout τ)
    (projected : project v = some w) (ρ : Source.STy) :
    let reached := ((Source.memSet a i w : Source.EM E Γ Unit) >>=
      fun _ => Source.memElem b j ρ).run initial
    ∃ r next nextHeap,
      writeReadActive spaces a i b j v ρ = some (r, next) ∧
      r.map project = reached.1.map some ∧
      next.active = spaces.active ∧ next.next = spaces.next ∧
      next.get next.active = some nextHeap ∧ HeapRep nextHeap reached.2.2.heap ∧
      HeapSpaceReachable next stack ∧
      reached.2 = (initial.1, { initial.2 with heap := reached.2.2.heap }) ∧
      ∀ id, id ≠ spaces.active → next.get id = spaces.get id := by
  let written := heap.setElement a i v
  obtain ⟨ha, hn, hh, hr, hothers⟩ := write_keeps_registry track active a i v
  obtain ⟨hresult, hheap, hframe⟩ :=
    setElement_then_element_run initial heap related a i b j v w projected ρ
  exact ⟨readAfterWrite written b j ρ, finishWrite spaces written, written.2,
    by simp only [writeReadActive, active, written],
    hresult, ha, hn, hh, hheap, hr, hframe, hothers⟩

/-- Restoring the immediate saved caller removes the entire written child space
    and retains the space counter and each other lookup. -/
theorem restore_after_active_write {spaces : HeapSpaces E} {stack : List Nat}
    {saved : Nat} {heap : HeapView E}
    (track : HeapSpaceReachable spaces (saved :: stack))
    (active : spaces.get spaces.active = some heap)
    (a i : Nat) (v : SVal E.layout τ) :
    let next := finishWrite spaces (heap.setElement a i v)
    let restored := next.restoreSpace saved
    restored.active = saved ∧ restored.next = spaces.next ∧
      restored.get spaces.active = none ∧ HeapSpaceReachable restored stack ∧
      ∀ id, id ≠ spaces.active → restored.get id = spaces.get id := by
  dsimp only
  let next := finishWrite spaces (heap.setElement a i v)
  obtain ⟨selected, counter, _, reached, others⟩ := write_keeps_registry track active a i v
  have gone : (next.restoreSpace saved).get next.active = none := by
    apply lookupSpace_absent
    intro entry membership
    exact bne_iff_ne.mp (List.mem_filter.mp membership).2
  refine ⟨rfl, counter, ?_, .leave reached, ?_⟩
  · exact (congrArg (fun id => (next.restoreSpace saved).get id) selected).symm.trans gone
  · intro id distinct
    have distinct' : id ≠ next.active := fun he => distinct (he.trans selected)
    exact (restore_other next saved id distinct').trans (others id distinct)

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.ActiveMemorySequence
