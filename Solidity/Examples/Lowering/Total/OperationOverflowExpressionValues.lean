import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites

namespace Solidity.Examples.Lowering.Total.OperationOverflowExpressionValues
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env := ⟨[]⟩

private def frame : Fr :=
  { this := ⟨0, by decide⟩, sender := ⟨0, by decide⟩, value := ⟨0, by decide⟩,
    static := false, contract := "C" }

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private abbrev fixed : STy := .fixedBytes 3 (by decide)
private abbrev ctx : RCtx := [fixed, .address false]
private def bytes : Source.Val env.layout fixed := .fixedBytes [5, 6, 7] rfl
private def addr : Solidity.Roadmap.Address := ⟨31, by decide⟩
private def locals : Source.Locals env.layout ctx := .cons bytes (.cons (.address addr) .nil)
private def staged : StageState env ctx := ⟨.ofSource locals initial, 0, .empty⟩
private def mark (s : StageState env ctx) (next : Nat) : StageState env ctx :=
  { s with core := { s.core with nextInvocation := next } }

private def observeOperand : LocationExpression env ctx := fun n {_} e =>
  match n, e with
  | 0, _ => OptionT.lift (SM.halt (.source .timeout))
  | _ + 1, .local i => OptionT.mk (ExceptT.mk fun s =>
    (.ok (some (.val (s.core.active.values.get i))), mark s (10 * s.core.nextInvocation + i.toNat + 1)))
  | _ + 1, _ => OptionT.lift (SM.halt (.source (.stuck "unexpected operand")))

private def left : Source.RExpr env ctx fixed := .local .here
private def right : Source.RExpr env ctx (.address false) := .local (.there .here)
private def args : Source.RArgs env ctx [fixed, .address false] := .cons left (.cons right .nil)

theorem tuple_keeps_typed_positions_and_order :
    (evalTupleValue observeOperand true 4 args).run.run staged =
      (.ok (some (.tuple (.cons (.val (embed bytes)) (.cons (.val (embed (.address addr))) .nil)))),
        mark staged 112) := rfl

theorem length_uses_declared_width_and_payable_keeps_address (G : Source.Glob env) :
    let count := intWrap (D := env.layout) .u8 3
    (evalLengthValue observeOperand frame true 3 (.int .u8) left).run.run staged =
      (.ok (some (.val (embed count))), mark staged 11) ∧
    (Source.evalE G frame 3 (.length left rfl)).run (locals, initial) = (.ok (.val count), (locals, initial)) ∧
    (evalPayableValue observeOperand true 3 right).run.run staged =
      (.ok (some (.val (embed (Source.Val.address (p := true) addr)))), mark staged 12) := ⟨rfl, rfl, rfl⟩

#print axioms evalTupleValue_source
#print axioms evalLengthValue_source
#print axioms evalPayableValue_source
#print axioms tuple_keeps_typed_positions_and_order
#print axioms length_uses_declared_width_and_payable_keeps_address

end Solidity.Examples.Lowering.Total.OperationOverflowExpressionValues
