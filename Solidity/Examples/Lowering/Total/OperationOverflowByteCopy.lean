import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives

namespace Solidity.Examples.Lowering.Total.OperationOverflowByteCopy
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

private def byte (value : UInt8) : Source.Val env.layout (.fixedBytes 1 (by decide)) :=
  .fixedBytes [value] rfl

private def seeded : St env :=
  let write : EM env [] Unit := do
    writeAt frame (path.go (.index 0)) (byte 17)
    writeAt frame (path.go (.index 1)) (byte 39)
  (write.run (.nil, initial)).2.2

private def staged : StageState env [] := ⟨.ofSource .nil seeded, 0, .empty⟩

theorem storage_bytes_copy_in_index_order :
    (SM.loadStorageBytes frame 3 path 0 2).run staged = (.ok [17, 39], staged) := by
  rfl

theorem storage_bytes_copy_preserves_nonzero_offset :
    (SM.loadStorageBytes frame 2 path 1 1).run staged = (.ok [39], staged) := by
  rfl

/-- Zero fuel still times out when all requested cells have already been read. -/
theorem storage_bytes_copy_checks_fuel_before_empty :
    (SM.loadStorageBytes frame 2 path 0 2).run staged = (.error (.source .timeout), staged) := by
  rfl

theorem storage_bytes_copy_reports_first_storage_error :
    (SM.loadStorageBytes frame 1 (path.go (.index 0)) 0 1).run staged =
      (.error (.source (.stuck "storage cell without a value")), staged) := by
  rfl

#print axioms readAt_original_run
#print axioms loadStorageBytes_state
#print axioms loadStorageBytes_original
#print axioms storage_bytes_copy_in_index_order
#print axioms storage_bytes_copy_preserves_nonzero_offset
#print axioms storage_bytes_copy_checks_fuel_before_empty
#print axioms storage_bytes_copy_reports_first_storage_error

end Solidity.Examples.Lowering.Total.OperationOverflowByteCopy
