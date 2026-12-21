import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives

namespace Solidity.Examples.Lowering.Total.OperationOverflowStorageCopyWrites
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

private def otherFrame : Fr := { frame with this := ⟨3, by decide⟩ }

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private def lengthValue (n : Int) : Source.Val env.layout (.int .u256) :=
  intWrap (D := env.layout) .u256 n

private def seeded : Source.EMState env [] :=
  let store : Source.EM env [] Unit := do
    Source.writeAt frame persistent (lengthValue 29)
    Source.writeAt frame temporary (lengthValue 41)
    Source.writeAt otherFrame temporary (lengthValue 17)
  (store.run (.nil, initial)).2

private def staged : StageState env [] := ⟨.ofSource seeded.1 seeded.2, 0, .empty⟩

theorem clear_uses_the_default_without_touching_other_storage :
    let left := ((SM.setCell frame temporary none).run staged).2
    let right := ((Source.setCell frame temporary none).run seeded).2
    let stageRead := fun F p => ((SM.readAt F p (.int .u256)).run left).1.map project
    let sourceRead := fun F p => ((Source.readAt F p (.int .u256)).run right).1
    (stageRead frame temporary, stageRead frame persistent, stageRead otherFrame temporary) =
      (.ok (some (lengthValue 0)), .ok (some (lengthValue 29)), .ok (some (lengthValue 17))) ∧
    (sourceRead frame temporary, sourceRead frame persistent, sourceRead otherFrame temporary) =
      (.ok (lengthValue 0), .ok (lengthValue 29), .ok (lengthValue 17)) := by
  exact ⟨rfl, rfl⟩

theorem type_failure_precedes_static_failure :
    let fixed := { frame with static := true }
    let bool : Source.Val env.layout .bool := .bool true
    (SM.writeAt fixed persistent (embed bool)).run staged =
      (.error (.source (.stuck "storage cell type")), staged) ∧
    (Source.writeAt fixed persistent bool).run seeded =
      (.error (.stuck "storage cell type"), seeded) ∧
    (SM.writeAt fixed persistent (embed (lengthValue 8))).run staged =
      (.error (.source (.revert [])), staged) ∧
    (Source.writeAt fixed persistent (lengthValue 8)).run seeded =
      (.error (.revert []), seeded) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms storageCopyState_setCell
#print axioms storageCopyState_writeAt
#print axioms clear_uses_the_default_without_touching_other_storage
#print axioms type_failure_precedes_static_failure

end Solidity.Examples.Lowering.Total.OperationOverflowStorageCopyWrites
