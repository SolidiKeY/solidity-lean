import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites

namespace Solidity.Examples.Lowering.Total.OperationOverflowExpressionComparison
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env := ⟨[]⟩

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private abbrev elem : STy := .int .u8
private abbrev ctx : RCtx := [elem, elem]

private def mark (s : StageState env ctx) (next : Nat) : StageState env ctx :=
  { s with core := { s.core with nextInvocation := next } }

private def values : Source.Locals env.layout ctx :=
  .cons (intWrap (D := env.layout) .u8 0) (.cons (intWrap (D := env.layout) .u8 31) .nil)

private def staged : StageState env ctx :=
  let input : StageState env ctx := ⟨.ofSource values initial, 0, .empty⟩
  { input with core :=
    { input.core with active := input.core.active.set .here (.wideInt false (.int 256 (by decide))) } }

private def recordOperand : LocationExpression env ctx := fun n {_} e =>
  match n, e with
  | 2, .local i => OptionT.mk (ExceptT.mk fun s =>
    (.ok (some (.val (s.core.active.values.get i))), mark s (10 * s.core.nextInvocation + i.toNat + 1)))
  | _, _ => OptionT.lift (SM.halt (.source (.stuck "wrong expression or fuel")))

private def left : Source.RExpr env ctx elem := .local .here
private def right : Source.RExpr env ctx elem := .local (.there .here)

theorem comparison_uses_native_key_and_legacy_order :
    (evalComparison recordOperand .legacy true 4 .gt left right).run.run staged =
      (.ok (some (.val (embed (.bool true)))), mark staged 121) := rfl

theorem rational_comparison_and_unsupported_operator :
    let input : StageState env [] := ⟨.ofSource .nil initial, 0, .empty⟩
    let a : Source.Q := ⟨-3, 2, by decide⟩
    let b : Source.Q := ⟨-4, 3, by decide⟩
    (evalConstantComparison false 1 .lt a b).run.run input =
      (.ok (some (.val (embed (.bool true)))), input) ∧
    (evalConstantComparison false 1 .add a b).run.run input =
      (.error (.source (.stuck "not a comparison")), input) := ⟨rfl, rfl⟩

#print axioms evalComparison_source
#print axioms evalConstantComparison_source
#print axioms comparison_uses_native_key_and_legacy_order
#print axioms rational_comparison_and_unsupported_operator

end Solidity.Examples.Lowering.Total.OperationOverflowExpressionComparison
