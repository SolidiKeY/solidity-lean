import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence

namespace Solidity.Examples.Lowering.Total.OperationOverflowExpressionOrder
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env := ⟨[]⟩

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private abbrev ctx : RCtx := [.bool, .bool]
private def values : Source.Locals env.layout ctx := .cons (.bool true) (.cons (.bool false) .nil)
private def staged : StageState env ctx := ⟨.ofSource values initial, 0, .empty⟩

private def marker (s : StageState env ctx) (n : Nat) : StageState env ctx :=
  { s with core := { s.core with nextInvocation := n } }

private def recordOperand : LocationExpression env ctx := fun n {_} e =>
  match n, e with
  | 0, _ => OptionT.lift (SM.halt (.source .timeout))
  | _ + 1, .local i => OptionT.mk (ExceptT.mk fun s =>
    (.ok (some (.val (s.core.active.values.get i))), marker s (10 * s.core.nextInvocation + i.toNat + 1)))
  | _ + 1, _ => OptionT.lift (SM.halt (.source (.stuck "unexpected operand")))

private def left : Source.RExpr env ctx .bool := .local .here
private def right : Source.RExpr env ctx .bool := .local (.there .here)
private def args : Source.RArgs env ctx [.bool, .bool] := .cons left (.cons right .nil)
private def resultLeft : SRVal env.layout .bool := .val (embed (.bool true))
private def resultRight : SRVal env.layout .bool := .val (embed (.bool false))

theorem pair_pipeline_controls_execution_order :
    (evalStagedPair recordOperand .viaIR 2 left right).run.run staged =
      (.ok (some (resultLeft, resultRight)), marker staged 112) ∧
    (evalStagedPair recordOperand .legacy 2 left right).run.run staged =
      (.ok (some (resultLeft, resultRight)), marker staged 121) := ⟨rfl, rfl⟩

theorem argument_order_keeps_positions :
    (evalStagedArgs recordOperand false 3 args).run.run staged =
      (.ok (some (.cons resultLeft (.cons resultRight .nil))), marker staged 112) ∧
    (evalStagedArgs recordOperand true 3 args).run.run staged =
      (.ok (some (.cons resultLeft (.cons resultRight .nil))), marker staged 121) := ⟨rfl, rfl⟩

theorem argument_timeout_keeps_only_reached_effects :
    (evalStagedArgs recordOperand false 2 args).run.run staged = (.error (.source .timeout), marker staged 11) ∧
    (evalStagedArgs recordOperand true 2 args).run.run staged = (.error (.source .timeout), staged) := ⟨rfl, rfl⟩

#print axioms evalStagedPair_source
#print axioms evalStagedArgs_source
#print axioms pair_pipeline_controls_execution_order
#print axioms argument_order_keeps_positions
#print axioms argument_timeout_keeps_only_reached_effects

end Solidity.Examples.Lowering.Total.OperationOverflowExpressionOrder
