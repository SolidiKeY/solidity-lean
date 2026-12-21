import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowStorageStoreCorrespondence
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env :=
  ⟨[⟨.stateVar, "left", some "C", false,
    .stateVar (.elem .bytes) none none none false "left" .none⟩,
    ⟨.stateVar, "right", some "C", false,
    .stateVar (.elem .bytes) none none none false "right" .none⟩]⟩

private def src : Source.SPath := ⟨⟨some "C", "left"⟩, []⟩
private def dst : Source.SPath := ⟨⟨some "C", "right"⟩, []⟩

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
    Source.writeLen frame src 1
    Source.writeAt frame (src.go (.index 0)) (byte 17)
    Source.writeLen frame dst 2
    Source.writeAt frame (dst.go (.index 0)) (byte 19)
    Source.writeAt frame (dst.go (.index 1)) (byte 23)
  (store.run (.nil, initial)).2

theorem storage_reference_copy_preserves_source_and_cleans_destination :
    let staged : StageState env [] := ⟨.ofSource seeded.1 seeded.2, 0, .empty⟩
    let ref : Source.Val env.layout (.bytes .storage) := .storRef rfl src
    let left := ((storageStoreAt frame 8).val (.bytes .storage) dst (embed ref)).run.run staged
    let right := (Source.storeVal frame 8 (.bytes .storage) dst ref).run seeded
    let stagedByte (p : Source.SPath) i := ((SM.readAt frame (p.go (.index i)) (.fixedBytes 1 (by decide))).run left.2).1.map project
    let sourceByte (p : Source.SPath) i := ((Source.readAt frame (p.go (.index i)) (.fixedBytes 1 (by decide))).run right.2).1
    (left.1, stagedByte src 0, stagedByte dst 0, stagedByte dst 1,
      ((SM.readAt frame dst (.int .u256)).run left.2).1.map project) =
      (.ok (some ()), .ok (some (byte 17)), .ok (some (byte 17)), .ok (some (byte 0)),
        .ok (some (lengthValue 1))) ∧
    (right.1, sourceByte src 0, sourceByte dst 0, sourceByte dst 1, ((Source.readLen frame dst).run right.2).1) =
      (.ok (), .ok (byte 17), .ok (byte 17), .ok (byte 0), .ok 1) := by
  exact ⟨rfl, rfl⟩

#print axioms storageStoreAt_source
#print axioms storage_reference_copy_preserves_source_and_cleans_destination

end Solidity.Examples.Lowering.Total.OperationOverflowStorageStoreCorrespondence
