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
  · rfl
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
        seeded s (singletonArray (.original (.bool false)))) := rfl

/-- The dangling read preserves its exact payload and the completed write;
    equality includes every field of the input state outside that heap update. -/
theorem read_failure_complete (s : StageState E Γ) :
    ActiveStateMemory.writeRead (seeded s (singletonArray (.original (.bool false))))
        0 0 4 0 (.original (.bool true)) .bool =
      some (.error (.stuck "dangling memory reference"),
        afterWrite s (singletonArray (.original (.bool false)))
          (overwritten (.original (.bool false)) (.original (.bool true)))) := rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference.ActiveStateMemory
