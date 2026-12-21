import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryReads

namespace Solidity.Examples.Lowering.Total.OperationOverflowLocationRead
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

theorem local_read_retains_pending :
    let input : StageState env [.int .u8] :=
      ⟨.ofSource (.cons (intWrap (D := env.layout) .u8 0) .nil) initial, 0, .empty⟩
    let staged := { input with core := { input.core with active := input.core.active.set .here pending } }
    (SM.readResolvedLocation frame (.local .here)).run staged = (.ok (some pending), staged) ∧
      project pending = none := ⟨rfl, rfl⟩

theorem memory_read_uses_active_space :
    let input : StageState env [] := ⟨.ofSource .nil initial, 0, .empty⟩
    let heap := (HeapView.ofHeap initial.heap).alloc
      ⟨.bytes .memory, SData.bytes [17, 26]⟩
    let staged := { input with core :=
      { input.core with
        heaps := (3, heap.1) :: input.core.heaps
        activeHeap := 3 } }
    let missing := { staged with core := { staged.core with activeHeap := 4 } }
    (SM.readResolvedLocation frame (.memByte heap.2 1)).run staged =
      (.ok (some (embed (.fixedBytes [26] rfl))), staged) ∧
    (SM.readResolvedLocation frame (.memByte heap.2 2)).run staged =
      (.error (.source (Source.Halt.revert (panicData .index))), staged) ∧
    (SM.readResolvedLocation frame (.memByte heap.2 1)).run missing = (.ok none, missing) :=
  ⟨rfl, rfl, rfl⟩

#print axioms readResolvedLocation_source
#print axioms local_read_retains_pending
#print axioms memory_read_uses_active_space

end Solidity.Examples.Lowering.Total.OperationOverflowLocationRead
