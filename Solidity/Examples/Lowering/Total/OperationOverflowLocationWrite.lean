import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites

namespace Solidity.Examples.Lowering.Total.OperationOverflowLocationWrite
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env := ⟨[]⟩

private def frame : Fr :=
  { this := ⟨0, by decide⟩, sender := ⟨0, by decide⟩, value := ⟨0, by decide⟩,
    static := false, contract := "C" }

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private def pending :
    Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal env.layout (.int .u8) :=
  .wideInt false (.int 256 (by decide))

theorem local_write_retains_pending :
    let input : StageState env [.int .u8] :=
      ⟨.ofSource (.cons (intWrap (D := env.layout) .u8 0) .nil) initial, 0, .empty⟩
    let result := ((SM.writeResolvedLocation frame 0 (.local .here) pending).run.run input)
    result.1 = .ok (some ()) ∧ result.2.core.active.values.get .here = pending ∧
      project (result.2.core.active.values.get .here) = none := ⟨rfl, rfl, rfl⟩

private def twoSpaces : StageState env [] :=
  let input : StageState env [] := ⟨.ofSource .nil initial, 0, .empty⟩
  let heap := (HeapView.ofHeap initial.heap).alloc ⟨.bytes .memory, SData.bytes [17, 26]⟩
  { input with core :=
    { input.core with
      heaps := (3, heap.1) :: input.core.heaps
      activeHeap := 3 } }

private def replacement : Source.Val env.layout (.fixedBytes 1 (by decide)) := .fixedBytes [31] rfl

theorem memory_byte_write_keeps_inactive_heap :
    let written := (SM.writeResolvedLocation frame 0 (.memByte 0 1) (embed replacement)).run.run twoSpaces
    written.1 = .ok (some ()) ∧
    ((written.2.core.spaces.get 3).bind fun heap => heap.get 0) =
      some ⟨.bytes .memory, SData.bytes [17, 31]⟩ ∧
    written.2.core.spaces.get 0 = twoSpaces.core.spaces.get 0 ∧
    (SM.writeResolvedLocation frame 0 (.memByte 0 2) (embed replacement)).run.run twoSpaces =
      (.error (.source (.revert (panicData .index))), twoSpaces) := ⟨rfl, rfl, rfl, rfl⟩

#print axioms writeResolvedLocation_source
#print axioms writeResolvedLocal_source
#print axioms local_write_retains_pending
#print axioms memory_byte_write_keeps_inactive_heap

end Solidity.Examples.Lowering.Total.OperationOverflowLocationWrite
