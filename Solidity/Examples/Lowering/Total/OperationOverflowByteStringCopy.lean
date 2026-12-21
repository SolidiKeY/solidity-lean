import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives

namespace Solidity.Examples.Lowering.Total.OperationOverflowByteStringCopy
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

private def withLength
    (value : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
      env.layout (.int .u256)) : StageState env [] :=
  ((SM.writeAt frame path value).run staged).2

theorem staged_length_controls_payload :
    let before := withLength (embed (intWrap (D := env.layout) .u256 2))
    (SM.loadStorageByteData (Data.bytes (D := env.layout) (l := .memory)) frame path 4).run before =
      (.ok (some (embedData (.bytes [17, 39]))), before) := by
  rfl

theorem empty_string_uses_zero_length :
    (SM.loadStorageByteData (Data.string (D := env.layout) (l := .memory)) frame path 2).run staged =
      (.ok (some (embedData (.string []))), staged) := by
  rfl

theorem bad_length_type_precedes_payload_timeout :
    (SM.loadStorageByteData (Data.bytes (D := env.layout) (l := .memory))
      frame (path.go (.index 0)) 1).run staged =
      (.error (.source (.stuck "storage cell type")), staged) := by
  rfl

theorem unprojectable_length_is_distinct :
    let before := withLength (.wideInt true (.int (-1) (by decide)))
    (SM.loadStorageByteData (Data.bytes (D := env.layout) (l := .memory)) frame path 1).run before =
      (.ok none, before) := by
  rfl

#print axioms observeStorageLength_original
#print axioms loadStorageByteData_state
#print axioms loadStorageBytesData_original
#print axioms loadStorageStringData_original
#print axioms staged_length_controls_payload
#print axioms empty_string_uses_zero_length
#print axioms bad_length_type_precedes_payload_timeout
#print axioms unprojectable_length_is_distinct

end Solidity.Examples.Lowering.Total.OperationOverflowByteStringCopy
