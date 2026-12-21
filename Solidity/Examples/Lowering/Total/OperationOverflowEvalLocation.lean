import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence

namespace Solidity.Examples.Lowering.Total.OperationOverflowEvalLocation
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
private abbrev idx : STy := .int .u256
private abbrev arr : STy := .array .memory elem (some 4)
private abbrev ctx : RCtx := [arr, idx]

private def locals : Source.Locals env.layout ctx :=
  .cons (.memRef rfl 9) (.cons (intWrap (D := env.layout) .u256 2) .nil)

private def staged : StageState env ctx := ⟨.ofSource locals initial, 0, .empty⟩

private def location : Source.RLVal env ctx elem :=
  .indexArray (.local .here) (by decide) (.local (.there .here)) (by decide)

private def mark (state : StageState env ctx) (next : Nat) : StageState env ctx :=
  { state with core := { state.core with nextInvocation := next } }

private def ordered : LocationExpression env ctx := fun fuel {_} expr =>
  match expr with
  | .local localIndex => OptionT.mk (ExceptT.mk fun state =>
    if fuel = 2 ∧ state.core.nextInvocation = localIndex.toNat + 1 then
      (.ok (some (.val (state.core.active.values.get localIndex))), mark state (state.core.nextInvocation + 1))
    else (.error (.source (.stuck "wrong operand order or fuel")), state))
  | _ => OptionT.lift (SM.halt (.source (.stuck "unexpected operand")))

private def noKey : LocationKey env ctx := fun _ {_} _ =>
  OptionT.lift (SM.halt (.source (.stuck "unexpected key")))

theorem location_runs_base_then_index_at_predecessor (G : Source.Glob env) :
    (evalLocation ordered noKey frame 3 location).run.run staged =
      (.ok (some (.mem 9 2)), mark staged 3) ∧
    (Source.evalLoc G frame 3 location).run (locals, initial) = (.ok (.mem 9 2), (locals, initial)) :=
  ⟨rfl, rfl⟩

theorem location_zero_fuel_skips_operands :
    (evalLocation ordered noKey frame 0 location).run.run staged = (.error (.source .timeout), staged) := rfl

theorem location_bounds_failure_keeps_operand_state :
    let bad := locals.set (.there .here) (intWrap (D := env.layout) .u256 4)
    let initialStage : StageState env ctx := ⟨.ofSource bad initial, 0, .empty⟩
    (evalLocation ordered noKey frame 3 location).run.run initialStage =
      (.error (.source (.revert (panicData .index))), mark initialStage 3) := rfl

#print axioms evalLocation_source
#print axioms location_runs_base_then_index_at_predecessor
#print axioms location_zero_fuel_skips_operands
#print axioms location_bounds_failure_keeps_operand_state

end Solidity.Examples.Lowering.Total.OperationOverflowEvalLocation
