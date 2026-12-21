import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapSpaces
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryReads

namespace Solidity.Examples.Lowering.Total.OperationOverflowActiveMemory
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
open ActiveMemorySequence

private def initialArray (E : Source.Env) : HeapView E :=
  ((HeapView.ofHeap Source.Heap.empty).alloc
    ⟨.array .memory .bool (some 1),
      .array 1 (by intro m h; cases h; rfl) (fun _ => .val (.original (.bool false)))⟩).1

private def twoSpaces (E : Source.Env) : HeapSpaces E :=
  ⟨[(1, initialArray E), (0, initialArray E)], 1, 2⟩

/-- Both spaces use address zero. The active read sees the write while the saved space keeps its value. -/
theorem aliased_addresses_stay_in_separate_spaces (E : Source.Env) :
    (writeReadActive (twoSpaces E) 0 0 0 0 (.original (.bool true)) .bool).map
      (fun result => (result.1, (result.2.get 0).map fun heap => heap.element 0 0 .bool)) =
      some (.ok (.original (.bool true)), some (.ok (.original (.bool false)))) := by
  rfl

/-- Write failure takes precedence over a dangling read, preserving the exact registry. -/
theorem failed_write_keeps_exact_registry (E : Source.Env) :
    writeReadActive (twoSpaces E) 0 1 4 0 (.original (.bool true)) .bool =
      some (.error (.revert (Source.panicData .index)), twoSpaces E) := by
  rfl

/-- A later read failure retains the successful write and the saved space. -/
theorem failed_read_retains_write (E : Source.Env) :
    (writeReadActive (twoSpaces E) 0 0 4 0 (.original (.bool true)) .bool).map
      (fun result => (result.1,
        (result.2.get 1).map fun heap => heap.element 0 0 .bool,
        (result.2.get 0).map fun heap => heap.element 0 0 .bool)) =
      some (.error (.stuck "dangling memory reference"),
        some (.ok (.original (.bool true))), some (.ok (.original (.bool false)))) := by
  rfl

/-- Leaving the child after a write and failed read restores its saved caller,
    removes the child's shadow entries and leaves the next index advanced. -/
theorem failed_read_then_restore (E : Source.Env) :
    (writeReadActive (twoSpaces E) 0 0 4 0 (.original (.bool true)) .bool).map
      (fun result => result.2.restoreSpace 0) = some ⟨[(0, initialArray E)], 0, 2⟩ := by
  rfl

end Solidity.Examples.Lowering.Total.OperationOverflowActiveMemory
