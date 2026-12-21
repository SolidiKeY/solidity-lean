import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowStorageCopyDispatch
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

private def unexpectedWalk : StorageCopyWalkers env [] where
  elements := fun _ _ _ _ _ _ => SM.halt (.source (.stuck "unexpected array walk"))
  fields := fun _ _ _ _ _ => SM.halt (.source (.stuck "unexpected field walk"))

theorem exhausted_mapping_reports_timeout_first :
    (SM.loadStorageData unexpectedWalk frame 0 (.mapping .bool .bool) path).run staged =
      (.error (.source .timeout), staged) ∧
    (SM.loadStorageData unexpectedWalk frame 1 (.mapping .bool .bool) path).run staged =
      (.error (.source (.stuck "a mapping is not copied")), staged) := by
  exact ⟨rfl, rfl⟩

theorem scalar_fallback_keeps_the_staged_integer :
    let value : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
        env.layout (.int .u256) := .wideInt true (.int (-1) (by decide))
    let before := ((SM.writeAt frame path value).run staged).2
    (SM.loadStorageData unexpectedWalk frame 1 (.int .u256) path).run before =
      (.ok (some (.val value)), before) := by
  rfl

theorem bytes_dispatch_reads_the_effective_payload :
    let seed : SM env [] Unit := do
      SM.writeAt frame path (embed (intWrap (D := env.layout) .u256 1))
      let byte : Source.Val env.layout (.fixedBytes 1 (by decide)) := .fixedBytes [17] rfl
      SM.writeAt frame (path.go (.index 0)) (embed byte)
    let before := (seed.run staged).2
    (SM.loadStorageData unexpectedWalk frame 3 (.bytes .memory) path).run before =
      (.ok (some (embedData (.bytes [17]))), before) := by
  rfl

theorem struct_dispatch_keeps_the_selected_walk_state :
    let store : SM env [] Unit := SM.writeAt frame path (embed (intWrap (D := env.layout) .u256 8))
    let walk : StorageCopyWalkers env [] :=
      { unexpectedWalk with
        fields := fun _ fuel _ _ start =>
          if fuel = 2 ∧ start = 0 then do
            store
            SM.halt (.source .timeout)
          else SM.halt (.source (.stuck "unexpected traversal request")) }
    (SM.loadStorageData walk frame 3 (.struct .memory ⟨some "C", "Empty"⟩) path).run staged =
      (.error (.source .timeout), (store.run staged).2) := by
  rfl

#print axioms loadStorageData_original
#print axioms exhausted_mapping_reports_timeout_first
#print axioms scalar_fallback_keeps_the_staged_integer
#print axioms bytes_dispatch_reads_the_effective_payload
#print axioms struct_dispatch_keeps_the_selected_walk_state

end Solidity.Examples.Lowering.Total.OperationOverflowStorageCopyDispatch
