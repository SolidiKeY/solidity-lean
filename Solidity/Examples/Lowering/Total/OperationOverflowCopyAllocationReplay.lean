import Solidity.Backend.MemoryCopies.Interface
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapSpaces

/-! Reuse the existing nested storage-copy fixture and its partial timeout.
These are kernel controls for Source correspondence, not external EVM tests. -/
namespace Solidity.Examples.Lowering.Total.OperationOverflowCopyAllocationReplay
open Solidity.Correctness.Lowering.Total.OperationOverflowAllocation
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
open Solidity.Backend.MemoryCopies

private theorem control {E : Source.Env} {Γ : Source.RCtx} {frame : Source.Fr}
    {fuel : Nat} {τ : Source.STy} {path : Source.SPath} {before after : Source.EMState E Γ}
    {outcome : Source.R (Source.Data E.layout τ)}
    (execution : (Source.loadMem frame fuel τ path).run before = (outcome, after))
    (count : Nat) (growth : after.2.heap.next = before.2.heap.next + count) :
    Corresponds before (outcome, after) (HeapSpaces.ofHeap before.2.heap) ∧
      ∃ xs : Objects E.layout, xs.length = count ∧ replay before.2.heap xs = after.2.heap := by
  have bridge := loadMem_corresponds frame fuel τ path before
    (HeapSpaces.ofHeap before.2.heap) (HeapView.ofHeap before.2.heap) rfl
    (heapRep_original before.2.heap)
  rw [execution] at bridge
  refine ⟨bridge, ?_⟩
  obtain ⟨xs, hx⟩ := loadMem_traced (E := E) (Γ := Γ) frame fuel τ path before
  rw [execution] at hx
  have size := replay_next before.2.heap xs
  rw [hx, growth] at size
  exact ⟨xs, by omega, hx⟩

/-- Copying the existing nested array succeeds with two fresh child allocations. -/
def nested_success := control SourceFramesControls.nested_load 2 rfl

/-- A timeout after the first child replays one allocation, retaining the halt
and reached state instead of rolling back to the input heap. -/
def partial_allocation_failure := control SourceFramesControls.load_partial_timeout 1 rfl

#print axioms nested_success
#print axioms partial_allocation_failure
end Solidity.Examples.Lowering.Total.OperationOverflowCopyAllocationReplay
