import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives

namespace Solidity.Examples.Lowering.Total.OperationOverflowStorageCopyState
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env :=
  ⟨[⟨.stateVar, "data", some "C", false,
    .stateVar (.elem .bytes) none none none false "data" .none⟩,
    ⟨.stateVar, "temporary", some "C", false,
    .stateVar (.elem .bytes) none none none true "temporary" .none⟩]⟩

private def persistent : Source.SPath := ⟨⟨some "C", "data"⟩, []⟩
private def temporary : Source.SPath := ⟨⟨some "C", "temporary"⟩, []⟩

private def frame : Fr :=
  { this := ⟨1, by decide⟩, sender := ⟨2, by decide⟩, value := ⟨0, by decide⟩,
    static := false, contract := "C" }

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private def lengthValue (n : Int) : Source.Val env.layout (.int .u256) :=
  intWrap (D := env.layout) .u256 n

private def seeded : Source.EMState env [] :=
  let store : Source.EM env [] Unit := do
    Source.writeAt frame persistent (lengthValue 29)
    Source.writeAt frame temporary (lengthValue 41)
  (store.run (.nil, initial)).2

private def staged : StageState env [] := ⟨.ofSource seeded.1 seeded.2, 0, .empty⟩

/-- An allocation with a rejected reference type still advances the heap,
and the two effective storage locations stay distinct. -/
theorem failed_reference_allocation_keeps_effective_storage :
    let data : SData env.layout (.bytes .storage) := .bytes [17]
    (MemoryReferenceAllocation.allocMemoryRef staged data).map (fun (result, reached) =>
      (result, (reached.core.spaces.get 0).map HeapView.next,
        ((SM.readAt frame persistent (.int .u256)).run reached).1.map project,
        ((SM.readAt frame temporary (.int .u256)).run reached).1.map project)) =
      some (.error (.source (.stuck "memory reference type")), some 1,
        .ok (some (lengthValue 29)), .ok (some (lengthValue 41))) := by
  rfl

theorem pending_integer_is_distinct_from_absent_storage :
    let value : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
        env.layout (.int .u256) := .wideInt true (.int (-1) (by decide))
    ¬ CopyStorageCellRep (some value) none := by
  exact CopyStorageCellRep.unprojectable rfl none

#print axioms storageCopyStateRep_original
#print axioms storageCopyStateRep_replaceHeap
#print axioms storageCopyState_readAt
#print axioms storageCopyState_allocRef
#print axioms failed_reference_allocation_keeps_effective_storage
#print axioms pending_integer_is_distinct_from_absent_storage

end Solidity.Examples.Lowering.Total.OperationOverflowStorageCopyState
