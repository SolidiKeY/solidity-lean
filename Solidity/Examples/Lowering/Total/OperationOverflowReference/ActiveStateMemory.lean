import Solidity.Correctness.Lowering.Total.OperationOverflowReference.ActiveStateMemory

/-! Complete-state controls for the bounded active-memory checkpoint of
`Solidity.Goals.lowerLoopsCorrect`; these do not establish that root goal. -/
namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.ActiveStateMemory
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate
variable {E : Source.Env} {Γ : Source.RCtx} {τ : Source.STy}

private def singletonArray (v : Candidate.SVal E.layout τ) : HeapView E :=
  ((HeapView.ofHeap Source.Heap.empty).alloc
    ⟨.array .memory τ (some 1),
      .array 1 (by intro m h; cases h; rfl) (fun _ => .val v)⟩).1

private def overwritten (old v : Candidate.SVal E.layout τ) : HeapView E :=
  { singletonArray old with objects :=
      (0, ⟨.array .memory τ (some 1),
        .array 1 (by intro m h; cases h; rfl)
          (fun j => if j.val = 0 then .val v else .val old)⟩) ::
        (singletonArray old).objects }

/-- The caller and child deliberately reuse address zero. Other state, including
    any pending captures and the complete dependent history, is arbitrary. -/
private def seeded (s : StageState E Γ) (heap : HeapView E) : StageState E Γ :=
  { s with core := { s.core with
      heaps := [(1, heap), (0, heap)]
      activeHeap := 1, nextHeap := 2 } }

private def afterWrite (s : StageState E Γ) (old next : HeapView E) : StageState E Γ :=
  { s with core := { s.core with
      heaps := [(1, next), (1, old), (0, old)]
      activeHeap := 1, nextHeap := 2 } }

private def pending (E : Source.Env) : Candidate.SVal E.layout (.int Source.IntTy.u8) :=
  .wideInt false (.int 256 (by decide))

/-- The out-of-range wide carrier survives both the write and aliased read.
    The equation compares the entire returned StageState, for every history. -/
theorem pending_wide_complete (s : StageState E Γ) :
    let old : Candidate.SVal E.layout (.int Source.IntTy.u8) := .original (Source.intWrap Source.IntTy.u8 0)
    ActiveStateMemory.writeRead (seeded s (singletonArray old))
        0 0 0 0 (pending E) (.int Source.IntTy.u8) =
      some (.ok (pending E), afterWrite s (singletonArray old) (overwritten old (pending E))) ∧
      project (pending E) = none := by
  constructor
  · rw [ActiveStateMemory.writeRead_exact]
    rfl
  · exact project_wide_out_of_range Source.IntTy.u8 false 256 (by decide) (by decide)

/-- An aliased read observes the new child value, while the exact returned state
    retains the old caller heap and both registry shadow entries. -/
theorem aliased_read_complete (s : StageState E Γ) :
    ActiveStateMemory.writeRead (seeded s (singletonArray (.original (.bool false))))
        0 0 0 0 (.original (.bool true)) .bool =
      some (.ok (.original (.bool true)),
        afterWrite s (singletonArray (.original (.bool false)))
          (overwritten (.original (.bool false)) (.original (.bool true)))) := rfl

/-- An invalid write index wins over the dangling read address, and leaves
    the complete input state unchanged, including arbitrary history. -/
theorem first_failure_complete (s : StageState E Γ) :
    ActiveStateMemory.writeRead (seeded s (singletonArray (.original (.bool false))))
        0 1 4 0 (.original (.bool true)) .bool =
      some (.error (.revert (Source.panicData .index)),
        seeded s (singletonArray (.original (.bool false)))) := by
  exact ActiveStateMemory.writeRead_failed_write _ 0 1 4 0
    (.original (.bool true)) .bool (singletonArray (.original (.bool false))) rfl
    (.revert (Source.panicData .index)) rfl

/-- The dangling read preserves its exact payload and the completed write;
    equality includes every field of the input state outside that heap update. -/
theorem read_failure_complete (s : StageState E Γ) :
    ActiveStateMemory.writeRead (seeded s (singletonArray (.original (.bool false))))
        0 0 4 0 (.original (.bool true)) .bool =
      some (.error (.stuck "dangling memory reference"),
        afterWrite s (singletonArray (.original (.bool false)))
          (overwritten (.original (.bool false)) (.original (.bool true)))) := by
  exact ActiveStateMemory.writeRead_failed_read _ 0 0 4 0
    (.original (.bool true)) .bool (singletonArray (.original (.bool false)))
    (overwritten (.original (.bool false)) (.original (.bool true))) rfl rfl
    (.stuck "dangling memory reference") rfl

/-- An absent registry is distinct from a reached empty heap, even for an
    unprojectable pending operand and arbitrary surrounding state/history. -/
theorem absent_registry (s : StageState E Γ) :
    ActiveStateMemory.writeRead { s with core := { s.core with heaps := [] } }
      0 0 0 0 (pending E) (.int Source.IntTy.u8) = none :=
  ActiveStateMemory.writeRead_absent _ _ _ _ _ _ _ rfl

/-- Reachability supplies availability even when a pending write to an empty
    heap fails. The failure retains the complete state and registry reachability. -/
theorem empty_reached_failure (s : StageState E Γ) :
    let input := { s with core := s.core.setSpaces (.ofHeap Source.Heap.empty) }
    ∃ r next,
      ActiveStateMemory.writeRead input 0 0 0 0 (pending E) (.int Source.IntTy.u8) =
        some (r, next) ∧ next = input ∧ HeapSpaceReachable next.core.spaces [] := by
  dsimp only
  let input := { s with core := s.core.setSpaces (.ofHeap Source.Heap.empty) }
  obtain ⟨r, next, ran, _, _, reachable, _⟩ :=
    ActiveStateMemory.writeRead_reachable input (.original Source.Heap.empty)
      0 0 0 0 (pending E) (.int Source.IntTy.u8)
  have failed : ActiveStateMemory.writeRead input 0 0 0 0 (pending E)
      (.int Source.IntTy.u8) = some (.error (.stuck "dangling memory reference"), input) := rfl
  have same := (Option.some.inj (ran.symm.trans failed))
  exact ⟨r, next, ran, congrArg Prod.snd same, reachable⟩

/-- Initialization discharges the local representation and projection premises.
    Compare the actual Source sequence while retaining an arbitrary saved history;
    no assumption requires the write or read to succeed. -/
theorem initialized_source_sequence (l : Source.Locals E.layout Γ) (s : Source.St E)
    (history : History E n) (a i b j : Nat) (value : Bool) :
    let input : StageState E Γ := ⟨StateCore.ofSource l s, n, history⟩
    let reached := ((Source.memSet a i (.bool value) : Source.EM E Γ Unit) >>=
      fun _ => Source.memElem b j .bool).run (l, s)
    ∃ r next, ActiveStateMemory.writeRead input a i b j (.original (.bool value)) .bool =
        some (r, next) ∧ r.map project = reached.1.map some ∧
      reached.2 = (l, { s with heap := reached.2.2.heap }) ∧
      (⟨next.length, next.history⟩ : Σ k, History E k) = ⟨n, history⟩ := by
  dsimp only
  let input : StageState E Γ := ⟨StateCore.ofSource l s, n, history⟩
  obtain ⟨r, next, _, ran, result, _, _, _, _, _, frame, _, _⟩ :=
    ActiveStateMemory.writeRead_source input (l, s) (.original s.heap)
      (heap := .ofHeap s.heap) rfl (heapRep_original s.heap)
      a i b j (.original (.bool value)) (.bool value) rfl .bool
  obtain ⟨_, _, _, _, _, _, _, kept⟩ :=
    ActiveStateMemory.writeRead_retained input a i b j (.original (.bool value)) .bool
      r next ran
  exact ⟨r, next, ran, result, frame, kept⟩

end Solidity.Examples.Lowering.Total.OperationOverflowReference.ActiveStateMemory
