import Lean.Elab.Term
import Lean.Util.CollectAxioms
import Solidity.Source.AssumptionV2.EventApproximation.Successor
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Source.AssumptionV2EventSuccessor
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.SemanticsExamples
open Solidity.Source.AssumptionV2.EventSuccessor

abbrev Ctx : RCtx := [.address true, .address true, .int IntTy.u256]
def locals : Locals E0.layout Ctx :=
  .cons (.address (addr 9)) (.cons (.address (addr 10)) (.cons (.int 0 (by decide)) .nil))
def amount : RExpr E0 Ctx (.int IntTy.u256) := .local (.there (.there .here))
/-- Solidity `a.send(amount)` on the first local address. -/
def sendA : RExpr E0 Ctx .bool := .send (.local .here) amount
def callA : Solidity.Roadmap.Event := .call (addr 9) (word 0) [] false
def answer : Solidity.Roadmap.Event := .answer (.success []) none

abbrev G : Glob E0 := G0 .viaIR
abbrev program : Program G.prog := Program.legacy P0

def sendInvocation : Traversal.Invocation E0 Ctx (RVal E0.layout .bool) :=
  .expression F0 true [] [] sendA
def dispatchInvocation (input : Solidity.Roadmap.Bytes) : Traversal.Invocation E0 [] Solidity.Roadmap.Bytes :=
  .dispatch F0 [] [] input

/-- The real `a.send(0)` expression: horizon 3 stops after the call event,
horizon 4 reaches the environment answer. The pair below is not trivial. -/
theorem send_runs :
    ((sendInvocation.run G program none 3).run (locals, s0)) =
      (.error (.source .timeout), (locals, { s0 with events := [callA] })) ∧
    ((sendInvocation.run G program none 4).run (locals, s0)).2.2.events = [callA, answer] := by
  exact ⟨rfl, rfl⟩

/-- The assembled step applied to the actual pair (horizons 2 and 3) of a real
program, with the control arms as the only named premises. -/
theorem assembled_step
    (hStatement : StatementArm G program none 2 (family G program none 2) (family G program none 3))
    (hItems : ItemsArm G program none 2 (family G program none 2) (family G program none 3))
    (hLoop : LoopArm G program none 2 (family G program none 2) (family G program none 3))
    (hModifiers : ModifiersArm G program none 2 (family G program none 2) (family G program none 3))
    (ih : FamilyEventApprox (family G program none 2) (family G program none 3)) :
    FamilyEventApprox (family G program none 3) (family G program none 4) :=
  family_step G program none 2 hStatement hItems hLoop hModifiers ih

/-- The assembled family comparison reaches actual `a.send(0)` evaluation through
`inFamily_actual`: the timeout trace is a prefix of the answered trace. -/
theorem assembled_send
    (hStatement : StatementArm G program none 2 (family G program none 2) (family G program none 3))
    (hItems : ItemsArm G program none 2 (family G program none 2) (family G program none 3))
    (hLoop : LoopArm G program none 2 (family G program none 2) (family G program none 3))
    (hModifiers : ModifiersArm G program none 2 (family G program none 2) (family G program none 3))
    (ih : FamilyEventApprox (family G program none 2) (family G program none 3)) :
    EventApprox (sendInvocation.run G program none 3) (sendInvocation.run G program none 4) :=
  FamilyEventApprox.run G program none
    (assembled_step hStatement hItems hLoop hModifiers ih) sendInvocation

/-- Landed expression arm: the successor's expression case needs only the
predecessor comparison, read at actual evaluation through `inFamily_actual`. -/
theorem landed_expression (n : Nat)
    (ih : FamilyEventApprox (family G program none n) (family G program none (n + 1))) :
    EventApprox (sendInvocation.run G program none (n + 1))
      (sendInvocation.run G program none (n + 2)) := by
  rw [← Traversal.Invocation.inFamily_actual, ← Traversal.Invocation.inFamily_actual]
  exact EventExpressions.expression ih G program none n F0 true [] [] sendA

/-- Landed dispatch arm: the same predecessor comparison alone compares actual
dispatch of arbitrary calldata at the successor horizons. -/
theorem landed_dispatch (n : Nat) (input : Solidity.Roadmap.Bytes)
    (ih : FamilyEventApprox (family G program none n) (family G program none (n + 1))) :
    EventApprox ((dispatchInvocation input).run G program none (n + 1))
      ((dispatchInvocation input).run G program none (n + 2)) := by
  rw [← Traversal.Invocation.inFamily_actual, ← Traversal.Invocation.inFamily_actual]
  exact RuntimeEvent.dispatch G program none n ih F0 [] [] input

end Solidity.Examples.Source.AssumptionV2EventSuccessor

-- Exact transitive audit: reject both additions and removals, not only nonstandard axioms.
open Lean Elab Command in
run_elab do
  let targets := [``Solidity.Source.AssumptionV2.EventSuccessor.successor,
    ``Solidity.Source.AssumptionV2.EventSuccessor.family_step,
    ``Solidity.Examples.Source.AssumptionV2EventSuccessor.send_runs,
    ``Solidity.Examples.Source.AssumptionV2EventSuccessor.assembled_step,
    ``Solidity.Examples.Source.AssumptionV2EventSuccessor.assembled_send,
    ``Solidity.Examples.Source.AssumptionV2EventSuccessor.landed_expression,
    ``Solidity.Examples.Source.AssumptionV2EventSuccessor.landed_dispatch]
  let expected := [``propext, ``Classical.choice, ``Quot.sound]
  for target in targets do
    let dependencies ← collectAxioms target
    unless dependencies.size == expected.length && dependencies.all expected.contains &&
        expected.all dependencies.contains do
      throwError "unexpected exact dependency set for {target}: {dependencies}"
  logInfo m!"event-successor dependency audit: {targets.length} exact standard dependency sets"
