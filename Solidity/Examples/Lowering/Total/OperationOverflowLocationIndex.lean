import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence

namespace Solidity.Examples.Lowering.Total.OperationOverflowLocationIndex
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

private def itemType : STy := .array .calldata (.int .u8) (some 2)
private def outer : Source.Val env.layout (.array .calldata itemType (some 3)) :=
  .cdRef rfl 32 0

theorem fixed_calldata_length_and_element_stride :
    (SM.lengthOfResolved frame (embed outer)).run staged = (.ok (some 3), staged) ∧
    (SM.indexArrayResolved frame (embed outer) 1).run staged =
      (.ok (some (.cdFixedArray 2 96)), staged) ∧
    ((Source.indexLoc frame outer 1 : Source.EM env [] _).run (.nil, initial)).1 =
      .ok (.cdFixedArray 2 96) := ⟨rfl, rfl, rfl⟩

theorem resolved_array_bounds_preserves_panic :
    (SM.indexArrayResolved frame (embed outer) 3).run staged =
      (.error (.source (.revert (panicData .index))), staged) := rfl

#print axioms lengthOfResolved_source
#print axioms indexArrayResolved_source
#print axioms fixed_calldata_length_and_element_stride
#print axioms resolved_array_bounds_preserves_panic

end Solidity.Examples.Lowering.Total.OperationOverflowLocationIndex
