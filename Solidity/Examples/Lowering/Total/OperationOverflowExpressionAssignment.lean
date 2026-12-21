import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites

namespace Solidity.Examples.Lowering.Total.OperationOverflowExpressionAssignment
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env := ⟨[]⟩

private def frame : Fr :=
  { this := ⟨0, by decide⟩, sender := ⟨0, by decide⟩, value := ⟨0, by decide⟩,
    static := false, contract := "C" }

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private abbrev elem : STy := .int .u8
private abbrev index : STy := .int .u256
private abbrev arr : STy := .array .memory elem (some 2)
private abbrev ctx : RCtx := [elem, arr, index]

private def value : Source.Val env.layout elem := intWrap (D := env.layout) .u8 31
private def locals : Source.Locals env.layout ctx :=
  .cons value (.cons (.memRef rfl 0) (.cons (intWrap (D := env.layout) .u256 1) .nil))

private def initialStage : StageState env ctx :=
  let s : StageState env ctx := ⟨.ofSource locals initial, 0, .empty⟩
  let array : SData env.layout arr := .array 2 (fun _ h => (Option.some.inj h).symm)
    (fun _ => .val (embed (intWrap (D := env.layout) .u8 7)))
  let allocated := (HeapView.ofHeap initial.heap).alloc ⟨arr, array⟩
  { s with core := s.core.setSpaces (s.core.spaces.replaceActive allocated.1) }

private def ordered : LocationExpression env ctx := fun fuel {_} expr =>
  match expr with
  | .local i => OptionT.mk (ExceptT.mk fun s =>
    if fuel = (if i.toNat = 0 then 3 else 2) ∧ s.core.nextInvocation = i.toNat + 1 then
      (.ok (some (.val (s.core.active.values.get i))),
        { s with core := { s.core with nextInvocation := s.core.nextInvocation + 1 } })
    else (.error (.source (.stuck "wrong expression order or fuel")), s))
  | _ => OptionT.lift (SM.halt (.source (.stuck "unexpected operand")))

private def lhs : Source.RLVal env ctx elem :=
  .indexArray (.local (.there .here)) (by decide) (.local (.there (.there .here))) (by decide)

theorem assignment_rhs_precedes_array_destination :
    let written := (evalAssignment ordered frame true 4 lhs (.local .here)).run.run initialStage
    written.1 = .ok (some (.val (embed value))) ∧ written.2.core.nextInvocation = 4 ∧
      (written.2.core.spaces.get written.2.core.spaces.active).map (fun h => h.element 0 1 elem) =
        some (.ok (embed value)) := ⟨rfl, rfl, rfl⟩

theorem assignment_unknown_calldata_skips_children
    (child : LocationExpression env [.bytes .calldata]) (s : StageState env [.bytes .calldata]) :
    (evalAssignment child frame false 3 (.local .here) (.local .here)).run.run s =
      (.error (.source (.stuck "unsupported calldata observation")), s) := rfl

#print axioms evalAssignment_source
#print axioms assignment_rhs_precedes_array_destination
#print axioms assignment_unknown_calldata_skips_children

end Solidity.Examples.Lowering.Total.OperationOverflowExpressionAssignment
