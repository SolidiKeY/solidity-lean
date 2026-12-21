import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowAggregateCopy
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env :=
  ⟨[⟨.stateVar, "data", some "C", false,
    .stateVar (.elem .bytes) none none none false "data" .none⟩]⟩

private def path : Source.SPath := ⟨⟨some "C", "data"⟩, []⟩

private def frame : Fr :=
  { this := ⟨1, by decide⟩, sender := ⟨2, by decide⟩, value := ⟨0, by decide⟩,
    static := false, contract := "C" }

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private def staged : StageState env [] := ⟨.ofSource .nil initial, 0, .empty⟩

private def writeLength (n : Int) : SM env [] Unit :=
  SM.writeAt frame path (embed (intWrap (D := env.layout) .u256 n))

private def element : SData env.layout .bool := .val (embed (.bool true))

private def fixedWalker (fuel start : Nat) :
    SM env [] (Option (Fin 2 → SData env.layout .bool)) :=
  if fuel = 2 ∧ start = 0 then pure (some (fun _ => element))
  else SM.halt (.source .timeout)

private def dynamicWalker (fuel start len : Nat) :
    SM env [] (Option (Fin len → SData env.layout .bool)) :=
  if fuel = 2 ∧ start = 0 ∧ len = 2 then pure (some (fun _ => element))
  else SM.halt (.source .timeout)

theorem fixed_array_uses_residual_fuel_and_starts_at_zero :
    (SM.loadStorageFixedArray .memory 2 fixedWalker 3).run staged =
      (.ok (some (.array 2 (fun _ h => by cases h; rfl) (fun _ => element))), staged) := by
  rfl

theorem dynamic_array_uses_effective_staged_length :
    let before := ((writeLength 2).run staged).2
    (SM.loadStorageDynamicArray .memory frame path dynamicWalker 3).run before =
      (.ok (some (.array 2 (fun _ h => nomatch h) (fun _ => element))), before) := by
  rfl

theorem dynamic_length_failure_precedes_traversal :
    (SM.loadStorageDynamicArray .memory frame (path.go (.index 0)) dynamicWalker 1).run staged =
      (.error (.source (.stuck "storage cell type")), staged) := by
  rfl

private def emptyStruct : Source.DeclName := ⟨some "C", "Empty"⟩

theorem struct_keeps_state_from_failed_walk :
    let walk (_fuel _start : Nat) :
        SM env [] (Option (SDataList env.layout (env.layout.fields emptyStruct))) := do
      writeLength 8
      SM.halt (.source .timeout)
    (SM.loadStorageStruct .memory emptyStruct walk 3).run staged =
      (.error (.source .timeout), ((writeLength 8).run staged).2) := by
  rfl

#print axioms loadStorageFixedArray_source
#print axioms loadStorageStruct_source
#print axioms loadStorageDynamicArray_source
#print axioms loadStorageDynamicArray_original
#print axioms fixed_array_uses_residual_fuel_and_starts_at_zero
#print axioms dynamic_array_uses_effective_staged_length
#print axioms dynamic_length_failure_precedes_traversal
#print axioms struct_keeps_state_from_failed_walk

end Solidity.Examples.Lowering.Total.OperationOverflowAggregateCopy
