import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites

namespace Solidity.Examples.Lowering.Total.OperationOverflowArithmeticOperands
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env := ⟨[]⟩
private abbrev number : STy := .int .u8
private abbrev ctx : RCtx := [number, number]
private def leftValue : Source.Val env.layout number := .int 3 (by decide)
private def rightValue : Source.Val env.layout number := .int 9 (by decide)

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private def locals : Source.Locals env.layout ctx := .cons leftValue (.cons rightValue .nil)
private def staged : StageState env ctx := ⟨.ofSource locals initial, 0, .empty⟩
private def mark (s : StageState env ctx) (next : Nat) : StageState env ctx :=
  { s with core := { s.core with nextInvocation := next } }

private def observeOperand : LocationExpression env ctx := fun n {_} e =>
  match n, e with
  | 0, _ => OptionT.lift (SM.halt (.source .timeout))
  | _ + 1, .local i => OptionT.mk (ExceptT.mk fun s =>
    (.ok (some (.val (s.core.active.values.get i))), mark s (10 * s.core.nextInvocation + i.toNat + 1)))
  | _ + 1, .const q => pure (.const q)
  | _ + 1, .bool b => pure (.val (embed (.bool b)))
  | _ + 1, _ => OptionT.lift (SM.halt (.source (.stuck "unexpected operand")))

private def observeArithmetic : ArithmeticExecution env ctx number
  | .binary .sub left _ => OptionT.mk (ExceptT.mk fun s =>
      (.ok (some (.val left)), mark s (10 * s.core.nextInvocation + 7)))
  | _ => OptionT.lift (SM.halt (.source (.stuck "unexpected operation")))

private def left : Source.RExpr env ctx number := .local .here
private def right : Source.RExpr env ctx number := .local (.there .here)

/-- The selected pipeline changes the order of effects while the operation
receives the original syntactic operand positions exactly once. -/
theorem pair_pipeline_and_continuation_order :
    (evalBinaryArithmetic observeOperand observeArithmetic .viaIR true 3 .sub left right).run.run staged =
      (.ok (some (.val (embed leftValue))), mark staged 1127) ∧
    (evalBinaryArithmetic observeOperand observeArithmetic .legacy true 3 .sub left right).run.run staged =
      (.ok (some (.val (embed leftValue))), mark staged 1217) := ⟨rfl, rfl⟩

/-- A nonnumeric raw count at the arithmetic boundary fails before base
extraction. A typed integer count reaches base extraction and retains its effect. -/
theorem shift_extracts_amount_before_base (q : Q) :
    let unreachable : ArithmeticExecution env ctx (.rational q) := fun _ =>
      OptionT.lift (SM.halt (.source (.stuck "unexpected operation")))
    (evalShiftArithmetic observeOperand unreachable .viaIR true 3 .shl (.const q) (.bool false)).run.run staged =
      (.error (.source (.stuck "not an amount")), staged) ∧
    (evalShiftArithmetic observeOperand unreachable .viaIR true 3 .shl (.const q) right).run.run staged =
      (.error (.source (.stuck "not a plain value")), mark staged 12) := ⟨rfl, rfl⟩

#print axioms evalUnaryArithmetic_source
#print axioms evalBinaryArithmetic_source
#print axioms evalShiftArithmetic_source
#print axioms pair_pipeline_and_continuation_order
#print axioms shift_extracts_amount_before_base

end Solidity.Examples.Lowering.Total.OperationOverflowArithmeticOperands
