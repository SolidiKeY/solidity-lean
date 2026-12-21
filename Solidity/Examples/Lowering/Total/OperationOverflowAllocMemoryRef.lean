import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

namespace Solidity.Examples.Lowering.Total.OperationOverflowAllocMemoryRef
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
open MemoryReferenceAllocation

private def env : Env := ⟨[]⟩

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private def stage : StageState env [] := ⟨.ofSource .nil initial, 0, .empty⟩

theorem memory_bytes_return_fresh_reference :
    (allocMemoryRef stage (.bytes (l := .memory) [17])).map Prod.fst =
      some (.ok (embed (.memRef rfl 0))) := by
  rfl

/-- A non-memory type still consumes one allocation before reporting its error. -/
theorem storage_bytes_error_retains_allocation :
    (allocMemoryRef stage (.bytes (l := .storage) [17])).map
      (fun result => (result.1, (result.2.core.spaces.get 0).map HeapView.next)) =
      some (.error (.source (.stuck "memory reference type")), some 1) := by
  rfl

#print axioms allocMemoryRef_source
#print axioms allocMemoryRef_keeps_inactive
#print axioms allocMemoryRef_reachable
#print axioms memory_bytes_return_fresh_reference
#print axioms storage_bytes_error_retains_allocation

end Solidity.Examples.Lowering.Total.OperationOverflowAllocMemoryRef
