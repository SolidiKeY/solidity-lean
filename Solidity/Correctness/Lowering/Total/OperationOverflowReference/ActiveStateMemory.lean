import Solidity.Correctness.Lowering.Total.OperationOverflowReference.History
import Solidity.Correctness.Lowering.Total.OperationOverflowActiveMemory

/-! Complete staged-state lift of evaluated active-memory operands. This bounded
checkpoint advances `Solidity.Goals.lowerLoopsCorrect`; it does not supply the
pending-state Source bridge or an evaluator/production interface. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.ActiveStateMemory

variable {E : Source.Env}

/-- Preserve registry absence separately from the exact Source result. -/
def writeRead (s : StageState E Γ) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy) :
    Option (Source.R (SVal E.layout ρ) × StageState E Γ) :=
  (ActiveMemorySequence.writeReadActive s.core.spaces a i b j v ρ).map
    (fun reached => (reached.1, { s with core := s.core.setSpaces reached.2 }))

/-- Unconditional complete-state equation, including arbitrary pending values
and history. Only the selected successful heap write changes the core. -/
theorem writeRead_exact (s : StageState E Γ) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy) :
    writeRead s a i b j v ρ =
      match s.core.spaces.get s.core.spaces.active with
      | none => none
      | some heap =>
        let written := heap.setElement a i v
        some (ActiveMemorySequence.readAfterWrite written b j ρ,
          { s with core := (s.core.setSpaces
            (ActiveMemorySequence.finishWrite s.core.spaces written)) }) := by
  unfold writeRead ActiveMemorySequence.writeReadActive
  cases s.core.spaces.get s.core.spaces.active <;> rfl

/-- An absent registry entry is not reinterpreted as a halt. -/
theorem writeRead_absent (s : StageState E Γ) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy)
    (missing : s.core.spaces.get s.core.spaces.active = none) :
    writeRead s a i b j v ρ = none := by
  rw [writeRead_exact, missing]

/-- A failed first operation returns the original complete state, regardless
of the read operands or pending values anywhere in that state. -/
theorem writeRead_failed_write (s : StageState E Γ) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy) (heap : HeapView E)
    (active : s.core.spaces.get s.core.spaces.active = some heap)
    (err : Source.Halt) (failed : (heap.setElement a i v).1 = .error err) :
    writeRead s a i b j v ρ = some (.error err, s) := by
  rw [writeRead_exact, active]
  simp only [ActiveMemorySequence.readAfterWrite, ActiveMemorySequence.finishWrite, failed]
  rfl

/-- A later read failure keeps the completed write and its exact error. -/
theorem writeRead_failed_read (s : StageState E Γ) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy) (heap written : HeapView E)
    (active : s.core.spaces.get s.core.spaces.active = some heap)
    (updated : heap.setElement a i v = (.ok (), written))
    (err : Source.Halt) (failed : written.element b j ρ = .error err) :
    writeRead s a i b j v ρ = some (.error err,
      { s with core := s.core.setSpaces (s.core.spaces.replaceActive written) }) := by
  rw [writeRead_exact, active]
  simp only [updated, ActiveMemorySequence.readAfterWrite,
    ActiveMemorySequence.finishWrite, failed]

/-- Every returned state retains all non-registry fields and the entire history.
The dependent history pair records both length and content without a cast. -/
theorem writeRead_retained (s : StageState E Γ) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy) (r : Source.R (SVal E.layout ρ))
    (next : StageState E Γ) (ran : writeRead s a i b j v ρ = some (r, next)) :
    next.core.originalSnapshot = s.core.originalSnapshot ∧
    next.core.backing = s.core.backing ∧ next.core.active = s.core.active ∧
    next.core.suspended = s.core.suspended ∧ next.core.fnLocals = s.core.fnLocals ∧
    next.core.journal = s.core.journal ∧ next.core.nextInvocation = s.core.nextInvocation ∧
    (⟨next.length, next.history⟩ : Σ n, History E n) = ⟨s.length, s.history⟩ := by
  unfold writeRead at ran
  cases h : ActiveMemorySequence.writeReadActive s.core.spaces a i b j v ρ with
  | none => simp only [h, Option.map_none] at ran; contradiction
  | some reached =>
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ran
    rcases ran with ⟨_, hn⟩
    subst next
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Local reachability supplies availability; no separate success or validity
premise is required. Registry laws preserve identity, allocation and inactive heaps. -/
theorem writeRead_reachable (s : StageState E Γ) {stack : List Nat}
    (track : HeapSpaceReachable s.core.spaces stack) (a i b j : Nat)
    (v : SVal E.layout τ) (ρ : Source.STy) :
    ∃ r next, writeRead s a i b j v ρ = some (r, next) ∧
      next.core.activeHeap = s.core.activeHeap ∧ next.core.nextHeap = s.core.nextHeap ∧
      HeapSpaceReachable next.core.spaces stack ∧
      ∀ id, id ≠ s.core.activeHeap → next.core.spaces.get id = s.core.spaces.get id := by
  obtain ⟨heap, active, _, _⟩ := space_reachable_active track
  obtain ⟨ha, hn, _, hr, ho⟩ :=
    ActiveMemorySequence.write_keeps_registry track active a i v
  refine ⟨ActiveMemorySequence.readAfterWrite (heap.setElement a i v) b j ρ,
    { s with core := (s.core.setSpaces
    (ActiveMemorySequence.finishWrite s.core.spaces (heap.setElement a i v))) }, ?_,
    ha, hn, hr, ho⟩
  rw [writeRead_exact, active]

/-- Compatibility only: the same local HeapRep and operand projection as the
registry lemma. Unconditional update laws above impose neither assumption.
The Source equation retains its complete returned state, not just its heap. -/
theorem writeRead_source (s : StageState E Γ) {stack : List Nat} {heap : HeapView E}
    (initial : Source.EMState E Δ) (track : HeapSpaceReachable s.core.spaces stack)
    (active : s.core.spaces.get s.core.spaces.active = some heap)
    (related : HeapRep heap initial.2.heap) (a i b j : Nat)
    (v : SVal E.layout τ) (w : Source.Val E.layout τ)
    (projected : project v = some w) (ρ : Source.STy) :
    let reached := ((Source.memSet a i w : Source.EM E Δ Unit) >>=
      fun _ => Source.memElem b j ρ).run initial
    ∃ r next nextHeap,
      writeRead s a i b j v ρ = some (r, next) ∧
      r.map project = reached.1.map some ∧
      next.core.activeHeap = s.core.activeHeap ∧ next.core.nextHeap = s.core.nextHeap ∧
      next.core.spaces.get next.core.activeHeap = some nextHeap ∧
      HeapRep nextHeap reached.2.2.heap ∧ HeapSpaceReachable next.core.spaces stack ∧
      reached.2 = (initial.1, { initial.2 with heap := reached.2.2.heap }) ∧
      (∃ spaces, next = { s with core := s.core.setSpaces spaces }) ∧
      ∀ id, id ≠ s.core.activeHeap → next.core.spaces.get id = s.core.spaces.get id := by
  obtain ⟨r, spaces, nextHeap, ran, result, ha, hn, hh, rep, reach, frame, others⟩ :=
    ActiveMemorySequence.writeReadActive_source initial track active related
      a i b j v w projected ρ
  refine ⟨r, { s with core := s.core.setSpaces spaces }, nextHeap, ?_,
    result, ha, hn, hh, rep, reach, frame, ⟨spaces, rfl⟩, others⟩
  simp only [writeRead, ran, Option.map_some]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.ActiveStateMemory
