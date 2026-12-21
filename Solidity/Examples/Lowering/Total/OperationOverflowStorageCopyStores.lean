import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowStorageCopyStores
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

private def lengthValue (n : Int) : Source.Val env.layout (.int .u256) :=
  intWrap (D := env.layout) .u256 n

private def seeded : Source.EMState env [] :=
  let store : Source.EM env [] Unit := do
    Source.writeLen frame path 3
    Source.writeAt frame (path.go (.index 0)) (byte 17)
    Source.writeAt frame (path.go (.index 1)) (byte 39)
    Source.writeAt frame (path.go (.index 2)) (byte 42)
  (store.run (.nil, initial)).2

private def staged : StageState env [] := ⟨.ofSource seeded.1 seeded.2, 0, .empty⟩

private def readByte (s : StageState env []) (i : Nat) :=
  ((SM.readAt frame (path.go (.index i)) (.fixedBytes 1 (by decide))).run s).1.map project

private def readLength (s : StageState env []) :=
  ((SM.readAt frame path (.int .u256)).run s).1.map project

theorem shrink_writes_bytes_clears_the_suffix_and_updates_length :
    let run := ((storageStoreAt frame 5).data (.bytes .storage) path (.bytes (l := .memory) [9])).run.run staged
    (run.1, readByte run.2 0, readByte run.2 1, readByte run.2 2, readLength run.2) =
      (.ok (some ()), .ok (some (byte 9)), .ok (some (byte 0)), .ok (some (byte 0)),
        .ok (some (lengthValue 1))) := by
  rfl

theorem cleanup_timeout_preserves_partial_effects_and_old_length :
    let run := ((storageStoreAt frame 3).data (.bytes .storage) path (.bytes (l := .memory) [9])).run.run staged
    (run.1, readByte run.2 0, readByte run.2 1, readByte run.2 2, readLength run.2) =
      (.error (.source .timeout), .ok (some (byte 9)), .ok (some (byte 0)), .ok (some (byte 42)),
        .ok (some (lengthValue 3))) ∧
    let original := (Source.storeData frame 3 (.bytes .storage) path (Source.Data.bytes (l := .memory) [9])).run seeded
    let read i := ((Source.readAt frame (path.go (.index i)) (.fixedBytes 1 (by decide))).run original.2).1
    (original.1, read 0, read 1, read 2, ((Source.readLen frame path).run original.2).1) =
      (.error .timeout, .ok (byte 9), .ok (byte 0), .ok (byte 42), .ok 3) := by
  exact ⟨rfl, rfl⟩

theorem same_path_copy_runs_without_read_or_write :
    let ref : Source.Val env.layout (.bytes .storage) := .storRef rfl path
    ((storageStoreAt frame 1).val (.bytes .storage) path (embed ref)).run.run staged =
      (.ok (some ()), staged) ∧
    (Source.storeVal frame 1 (.bytes .storage) path ref).run seeded = (.ok (), seeded) := by
  exact ⟨rfl, rfl⟩

#print axioms storageClearAt_source
#print axioms storeCopyBytes_source
#print axioms shrink_writes_bytes_clears_the_suffix_and_updates_length
#print axioms cleanup_timeout_preserves_partial_effects_and_old_length
#print axioms same_path_copy_runs_without_read_or_write

end Solidity.Examples.Lowering.Total.OperationOverflowStorageCopyStores
