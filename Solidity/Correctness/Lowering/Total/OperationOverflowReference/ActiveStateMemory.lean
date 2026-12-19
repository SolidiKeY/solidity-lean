import Solidity.Correctness.Lowering.Total.OperationOverflowActiveMemory
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.History

/-!
# Active heap write/read on complete staged states

Lift `ActiveMemorySequence.writeReadActive` through `StateCore.spaces`/`setSpaces`
into a complete `StageState`. Operands are already evaluated. Absence of the active
heap stays `none`; the Source result is returned unchanged. The update laws below hold
for every staged state, pending values and history included; only the separate Source
compatibility lemma assumes the existing local representation and projection premises.
This is a partial checkpoint: no evaluator, halt or production interface is introduced.
-/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.ActiveMemorySequence

variable {E : Source.Env} {Γ : Source.RCtx}

/-- Replace the heap registry of a complete staged state, keeping every other field. -/
def withSpaces (s : StageState E Γ) (spaces : HeapSpaces E) : StageState E Γ :=
  { s with core := s.core.setSpaces spaces }

/-- Write `v` at element `i` of array `a`, then read element `j` of `b` with type `ρ`,
    both in the active heap of the complete staged state. -/
def writeReadState (s : StageState E Γ) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy) :
    Option (Source.R (SVal E.layout ρ) × StageState E Γ) :=
  (writeReadActive s.core.spaces a i b j v ρ).map fun r => (r.1, withSpaces s r.2)

theorem withSpaces_self (s : StageState E Γ) : withSpaces s s.core.spaces = s := rfl

/-- Every field outside the heap registry is retained, for any staged state. -/
theorem withSpaces_retained (s : StageState E Γ) (spaces : HeapSpaces E) :
    (withSpaces s spaces).core.spaces = spaces ∧
      (withSpaces s spaces).core.originalSnapshot = s.core.originalSnapshot ∧
      (withSpaces s spaces).core.backing = s.core.backing ∧
      (withSpaces s spaces).core.active = s.core.active ∧
      (withSpaces s spaces).core.suspended = s.core.suspended ∧
      (withSpaces s spaces).core.fnLocals = s.core.fnLocals ∧
      (withSpaces s spaces).core.journal = s.core.journal ∧
      (withSpaces s spaces).core.undo = s.core.undo ∧
      (withSpaces s spaces).core.nextInvocation = s.core.nextInvocation ∧
      (withSpaces s spaces).length = s.length ∧
      (withSpaces s spaces).history = s.history :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writeReadState_absent (s : StageState E Γ) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy)
    (missing : s.core.spaces.get s.core.spaces.active = none) :
    writeReadState s a i b j v ρ = none := by
  simp only [writeReadState, writeReadActive_absent _ a i b j v ρ missing, Option.map_none]

/-- Exact returned state for an arbitrary staged state whose active heap is present. -/
theorem writeReadState_exact (s : StageState E Γ) {heap : HeapView E}
    (active : s.core.spaces.get s.core.spaces.active = some heap)
    (a i b j : Nat) (v : SVal E.layout τ) (ρ : Source.STy) :
    writeReadState s a i b j v ρ =
      some (readAfterWrite (heap.setElement a i v) b j ρ,
        withSpaces s (finishWrite s.core.spaces (heap.setElement a i v))) := by
  simp only [writeReadState, writeReadActive, active, Option.map_some]

/-- A failed write short-circuits the read and returns the unchanged complete state. -/
theorem writeReadState_write_error (s : StageState E Γ) {heap : HeapView E}
    (active : s.core.spaces.get s.core.spaces.active = some heap)
    (a i b j : Nat) (v : SVal E.layout τ) (ρ : Source.STy) {err : Source.Halt}
    (failed : (heap.setElement a i v).1 = .error err) :
    writeReadState s a i b j v ρ = some (.error err, s) := by
  rw [writeReadState_exact s active]
  simp only [readAfterWrite, finishWrite, failed, withSpaces_self]

/-- After a successful write the read runs on the written heap; its exact result,
    including any error payload, is returned with the write retained. -/
theorem writeReadState_write_ok (s : StageState E Γ) {heap : HeapView E}
    (active : s.core.spaces.get s.core.spaces.active = some heap)
    (a i b j : Nat) (v : SVal E.layout τ) (ρ : Source.STy) {u : Unit}
    (written : (heap.setElement a i v).1 = .ok u) :
    writeReadState s a i b j v ρ =
      some ((heap.setElement a i v).2.element b j ρ,
        withSpaces s (s.core.spaces.replaceActive (heap.setElement a i v).2)) := by
  rw [writeReadState_exact s active]
  simp only [readAfterWrite, finishWrite, written]

/-- The local reachability invariant supplies the active heap, so the operation
    always returns; the registry keeps its active identity, allocation counter,
    inactive heaps and reachability. -/
theorem writeReadState_reachable (s : StageState E Γ) {stack : List Nat}
    (track : HeapSpaceReachable s.core.spaces stack)
    (a i b j : Nat) (v : SVal E.layout τ) (ρ : Source.STy) :
    ∃ heap, s.core.spaces.get s.core.spaces.active = some heap ∧
      writeReadState s a i b j v ρ =
        some (readAfterWrite (heap.setElement a i v) b j ρ,
          withSpaces s (finishWrite s.core.spaces (heap.setElement a i v))) ∧
      let next := finishWrite s.core.spaces (heap.setElement a i v)
      next.active = s.core.spaces.active ∧ next.next = s.core.spaces.next ∧
        next.get next.active = some (heap.setElement a i v).2 ∧
        HeapSpaceReachable next stack ∧
        ∀ id, id ≠ s.core.spaces.active → next.get id = s.core.spaces.get id := by
  obtain ⟨heap, active, _, _⟩ := space_reachable_active track
  exact ⟨heap, active, writeReadState_exact s active a i b j v ρ,
    write_keeps_registry track active a i v⟩

/-- Compatibility with Source under exactly the local premises of `writeReadActive_source`.
    The returned staged state is the registry update of the input, and the Source run
    changes only the Source heap. Only the active heaps are related here: no staged
    local, journal or backing correspondence with `initial` is claimed. -/
theorem writeReadState_source (s : StageState E Γ) {stack : List Nat} {heap : HeapView E}
    (initial : Source.EMState E Γ) (track : HeapSpaceReachable s.core.spaces stack)
    (active : s.core.spaces.get s.core.spaces.active = some heap)
    (related : HeapRep heap initial.2.heap)
    (a i b j : Nat) (v : SVal E.layout τ) (w : Source.Val E.layout τ)
    (projected : project v = some w) (ρ : Source.STy) :
    let reached := ((Source.memSet a i w : Source.EM E Γ Unit) >>=
      fun _ => Source.memElem b j ρ).run initial
    ∃ r next nextHeap,
      writeReadState s a i b j v ρ = some (r, withSpaces s next) ∧
      r.map project = reached.1.map some ∧
      next.active = s.core.spaces.active ∧ next.next = s.core.spaces.next ∧
      next.get next.active = some nextHeap ∧ HeapRep nextHeap reached.2.2.heap ∧
      HeapSpaceReachable next stack ∧
      reached.2 = (initial.1, { initial.2 with heap := reached.2.2.heap }) ∧
      ∀ id, id ≠ s.core.spaces.active → next.get id = s.core.spaces.get id := by
  obtain ⟨r, next, nextHeap, run, rest⟩ :=
    writeReadActive_source initial track active related a i b j v w projected ρ
  refine ⟨r, next, nextHeap, ?_, rest⟩
  simp only [writeReadState, run, Option.map_some]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.ActiveMemorySequence
