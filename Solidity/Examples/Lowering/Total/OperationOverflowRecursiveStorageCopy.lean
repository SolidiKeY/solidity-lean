import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowRecursiveStorageCopy
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def bundle : Source.DeclName := ⟨none, "Bundle"⟩

private def env : Env :=
  ⟨[⟨.struct, "Bundle", none, true, .struct "Bundle" (.structMember (.elem .bytes) "payload")
      (.cons (.structMember (.array (.elem .bool) .none) "flags") .nil)⟩,
    ⟨.stateVar, "batch", none, false,
      .stateVar (.array (.elem .bytes) .none) none none none false "batch" .none⟩,
    ⟨.stateVar, "record", none, false,
      .stateVar (.userType ⟨"Bundle", []⟩) none none none false "record" .none⟩]⟩

private def batch : Source.SPath := ⟨⟨none, "batch"⟩, []⟩
private def recordPath : Source.SPath := ⟨⟨none, "record"⟩, []⟩

private def frame : Fr :=
  { this := ⟨1, by decide⟩, sender := ⟨2, by decide⟩, value := ⟨0, by decide⟩,
    static := false, contract := "C" }

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private def staged : StageState env [] := ⟨.ofSource .nil initial, 0, .empty⟩

private def lengthWrite (path : Source.SPath) (n : Int) : SM env [] Unit :=
  SM.writeAt frame path (embed (intWrap (D := env.layout) .u256 n))

private def unavailableLength (path : Source.SPath) : SM env [] Unit :=
  let v : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
      env.layout (.int .u256) := .wideInt true (.int (-1) (by decide))
  SM.writeAt frame path v

private def activeNext (s : StageState env []) : Option Nat :=
  (s.core.spaces.get s.core.spaces.active).map HeapView.next

theorem nested_array_unavailable_child_preserves_previous_allocation :
    let setup : SM env [] Unit := do
      lengthWrite batch 2
      lengthWrite (batch.go (.index 0)) 0
      unavailableLength (batch.go (.index 1))
    let before := (setup.run staged).2
    let result := ((storageCopyAt frame 7).data (.array .memory (.bytes .memory) none) batch).run before
    (result.1, activeNext result.2) = (.ok none, some 1) := by
  rfl

theorem nested_array_timeout_preserves_previous_allocation :
    let setup : SM env [] Unit := do
      lengthWrite batch 2
      lengthWrite (batch.go (.index 0)) 0
      lengthWrite (batch.go (.index 1)) 2
    let before := (setup.run staged).2
    let result := ((storageCopyAt frame 6).data (.array .memory (.bytes .memory) none) batch).run before
    (result.1, activeNext result.2) = (.error (.source .timeout), some 1) := by
  rfl

theorem heterogeneous_fields_keep_the_first_allocation :
    let setup : SM env [] Unit := do
      lengthWrite (recordPath.go (.field 0)) 0
      unavailableLength (recordPath.go (.field 1))
    let before := (setup.run staged).2
    let result := ((storageCopyAt frame 7).data (.struct .memory bundle) recordPath).run before
    (result.1, activeNext result.2) = (.ok none, some 1) := by
  rfl

theorem source_and_staged_nested_copies_allocate_two_references :
    let setup : Source.EM env [] Unit := do
      Source.writeLen frame batch 2
      Source.writeLen frame (batch.go (.index 0)) 0
      Source.writeLen frame (batch.go (.index 1)) 0
    let before := (setup.run (.nil, initial)).2
    let τ : Source.STy := .array .memory (.bytes .memory) none
    let source := (Source.loadMem frame 7 τ batch).run before
    let candidate := ((storageCopyAt frame 7).data τ batch).run ⟨.ofSource before.1 before.2, 0, .empty⟩
    (source.1.isOk, candidate.1.isOk, source.2.2.heap.next, activeNext candidate.2) =
      (true, true, 2, some 2) := by
  rfl

#print axioms storageCopyElements_succ_source
#print axioms storageCopyFields_succ_source
#print axioms storageCopyElement_succ_source
#print axioms storageCopyAt_source
#print axioms nested_array_unavailable_child_preserves_previous_allocation
#print axioms nested_array_timeout_preserves_previous_allocation
#print axioms heterogeneous_fields_keep_the_first_allocation
#print axioms source_and_staged_nested_copies_allocate_two_references

end Solidity.Examples.Lowering.Total.OperationOverflowRecursiveStorageCopy
