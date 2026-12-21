import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence

namespace Solidity.Examples.Lowering.Total.OperationOverflowMappingKey
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env := ⟨[]⟩

private def frame : Fr :=
  { this := ⟨0, by decide⟩, sender := ⟨0, by decide⟩, value := ⟨0, by decide⟩,
    static := false, contract := "C" }

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private def staged : StageState env [] := ⟨.ofSource .nil initial, 0, .empty⟩

private def pending : SRVal env.layout (.int .u8) :=
  .val (.wideInt false (.int 256 (by decide)))

theorem key_uses_unprojectable_native_word :
    projectR pending = none ∧
    (mappingKey frame 0 pending).run.run staged = (.ok (some (.key (wordBytes (intWord 256)))), staged) :=
  ⟨rfl, rfl⟩

private def fromMemory : SRVal env.layout (.bytes .memory) := .val (embed (.memRef rfl 0))
private def path : Source.SPath := ⟨⟨some "C", "value"⟩, []⟩
private def fromStorage : SRVal env.layout (.bytes .storage) := .val (embed (.storRef rfl path))

theorem key_reads_active_memory_and_preserves_storage_timeout :
    let heap := (HeapView.ofHeap initial.heap).alloc ⟨.bytes .memory, SData.bytes [33, 87]⟩
    let input := { staged with core :=
      { staged.core with
        heaps := (3, heap.1) :: staged.core.heaps
        activeHeap := 3 } }
    (mappingKey frame 0 fromMemory).run.run input = (.ok (some (.key [33, 87])), input) ∧
    (mappingKey frame 0 fromStorage).run.run input = (.error (.source .timeout), input) := ⟨rfl, rfl⟩

#print axioms mappingKey_source
#print axioms evalLocation_withKeys_source
#print axioms key_uses_unprojectable_native_word
#print axioms key_reads_active_memory_and_preserves_storage_timeout

end Solidity.Examples.Lowering.Total.OperationOverflowMappingKey
