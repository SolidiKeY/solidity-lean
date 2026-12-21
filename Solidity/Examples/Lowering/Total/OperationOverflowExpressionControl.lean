import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites

namespace Solidity.Examples.Lowering.Total.OperationOverflowExpressionControl
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def env : Env := ⟨[]⟩

private def frame : Fr :=
  { this := ⟨0, by decide⟩, sender := ⟨0, by decide⟩, value := ⟨0, by decide⟩,
    static := false, contract := "C" }

private def initial : St env :=
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩,
    Source.Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩

private def mark {ctx : RCtx} (s : StageState env ctx) (next : Nat) : StageState env ctx :=
  { s with core := { s.core with nextInvocation := next } }

private def ordered (ctx : RCtx) : LocationExpression env ctx := fun fuel {_} expr =>
  match expr with
  | .local i => OptionT.mk (ExceptT.mk fun s =>
    if fuel = 2 ∧ s.core.nextInvocation = i.toNat + 1 then
      (.ok (some (.val (s.core.active.values.get i))), mark s (s.core.nextInvocation + 1))
    else (.error (.source (.stuck "wrong expression order or fuel")), s))
  | _ => OptionT.lift (SM.halt (.source (.stuck "unexpected operand")))

private abbrev boolCtx : RCtx := [.bool, .bool, .bool]
private def locals (first : Bool) : Source.Locals env.layout boolCtx :=
  .cons (.bool first) (.cons (.bool false) (.cons (.bool true) .nil))
private def stage (first : Bool) : StageState env boolCtx := ⟨.ofSource (locals first) initial, 0, .empty⟩
private def left : Source.RExpr env boolCtx .bool := .local .here
private def right : Source.RExpr env boolCtx .bool := .local (.there .here)
private def alternative : Source.RExpr env boolCtx .bool := .local (.there (.there .here))

theorem conditional_runs_only_selected_branch (G : Source.Glob env) :
    let input := stage true
    (evalConditional (ordered boolCtx) true 3 left right alternative).run.run input =
      (.ok (some (.val (embed (.bool false)))), mark input 3) ∧
    (Source.evalE G frame 3 (.cond left right alternative)).run (locals true, initial) =
      (.ok (.val (.bool false)), (locals true, initial)) := ⟨rfl, rfl⟩

theorem logical_operators_skip_the_right_operand :
    let t := stage true
    let f := stage false
    (evalShortCircuit (ordered boolCtx) true false 3 left right).run.run t =
      (.ok (some (.val (embed (.bool true)))), mark t 2) ∧
    (evalShortCircuit (ordered boolCtx) true true 3 left right).run.run f =
      (.ok (some (.val (embed (.bool false)))), mark f 2) := ⟨rfl, rfl⟩

theorem native_nonzero_key_evaluates_right_operand :
    let ctx := [STy.int .u8, .int .u8]
    let rhs := intWrap (D := env.layout) .u8 31
    let locals : Source.Locals env.layout ctx := .cons (intWrap (D := env.layout) .u8 0) (.cons rhs .nil)
    let input : StageState env ctx := ⟨.ofSource locals initial, 0, .empty⟩
    let pending := { input with core :=
      { input.core with active := input.core.active.set .here (.wideInt false (.int 256 (by decide))) } }
    (evalShortCircuit (ordered ctx) true true 3 (.local .here) (.local (.there .here))).run.run pending =
      (.ok (some (.val (embed rhs))), mark pending 3) := rfl

#print axioms evalConditional_source
#print axioms evalShortCircuit_source
#print axioms conditional_runs_only_selected_branch
#print axioms logical_operators_skip_the_right_operand
#print axioms native_nonzero_key_evaluates_right_operand

end Solidity.Examples.Lowering.Total.OperationOverflowExpressionControl
