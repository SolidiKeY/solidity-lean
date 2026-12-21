import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowCopyElementEntry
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

private def lengthValue (n : Int) : Source.Val env.layout (.int .u256) :=
  intWrap (D := env.layout) .u256 n

private def writeLength (n : Int) : SM env [] Unit :=
  SM.writeAt frame path (embed (lengthValue n))

theorem scalar_reads_staged_value_without_running_child :
    let before := ((writeLength 29).run staged).2
    let child (_ : Nat) : SM env [] (Option (SData env.layout (.int .u256))) :=
      SM.halt (.source .timeout)
    (SM.loadStorageElement child frame path 1).run before =
      (.ok (some (embed (lengthValue 29))), before) := by
  rfl

private def allocatingChild : Nat → SM env [] (Option (SData env.layout (.bytes .memory)))
  | 2 => ExceptT.mk fun before =>
    match MemoryReferenceAllocation.allocMemoryRef before (.bytes (l := .memory) [31]) with
    | none => (.ok none, before)
    | some (.error failure, reached) => (.error failure, reached)
    | some (.ok _, reached) => (.ok (some (.bytes [17])), reached)
  | _ => SM.halt (.source .timeout)

theorem reference_allocates_after_child_at_residual_fuel :
    let result := (SM.loadStorageElement allocatingChild frame path 3).run staged
    (result.1, (result.2.core.spaces.get 0).map HeapView.next) =
      (.ok (some (embed (.memRef rfl 1))), some 2) := by
  rfl

theorem child_halt_keeps_earlier_write_and_skips_allocation :
    let child (_ : Nat) : SM env [] (Option (SData env.layout (.bytes .memory))) := do
      writeLength 7
      SM.halt (.source .timeout)
    (SM.loadStorageElement child frame path 3).run staged =
      (.error (.source .timeout), ((writeLength 7).run staged).2) := by
  rfl

theorem allocation_type_error_keeps_reserved_heap_slot :
    let child (_ : Nat) : SM env [] (Option (SData env.layout (.bytes .storage))) :=
      pure (some (.bytes [17]))
    let result := (SM.loadStorageElement child frame path 2).run staged
    (result.1, (result.2.core.spaces.get 0).map HeapView.next) =
      (.error (.source (.stuck "memory reference type")), some 1) := by
  rfl

#print axioms loadStorageElement_zero
#print axioms loadStorageElement_scalar_run
#print axioms loadStorageElement_scalar_original
#print axioms loadStorageElement_reference_run
#print axioms loadStorageElement_reference_child_error
#print axioms loadStorageElement_reference_source
#print axioms scalar_reads_staged_value_without_running_child
#print axioms reference_allocates_after_child_at_residual_fuel
#print axioms child_halt_keeps_earlier_write_and_skips_allocation
#print axioms allocation_type_error_keeps_reserved_heap_slot

end Solidity.Examples.Lowering.Total.OperationOverflowCopyElementEntry
