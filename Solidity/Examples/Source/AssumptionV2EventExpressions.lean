import Lean.Elab.Term
import Lean.Util.CollectAxioms
import Solidity.Source.AssumptionV2.EventApproximation.Expressions
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Source.AssumptionV2EventExpressions
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.SemanticsExamples
local notation "srcGlob" => G0

abbrev Ctx : RCtx := [.address true, .address true, .int IntTy.u256]
def locals : Locals E0.layout Ctx :=
  .cons (.address (addr 9)) (.cons (.address (addr 10)) (.cons (.int 0 (by decide)) .nil))
def amount : RExpr E0 Ctx (.int IntTy.u256) := .local (.there (.there .here))
def sendA : RExpr E0 Ctx .bool := .send (.local .here) amount
def sendB : RExpr E0 Ctx .bool := .send (.local (.there .here)) amount
def callA : Solidity.Roadmap.Event := .call (addr 9) (word 0) [] false
def callB : Solidity.Roadmap.Event := .call (addr 10) (word 0) [] false
def answer : Solidity.Roadmap.Event := .answer (.success []) none

def payment (fuel : Nat) :=
  ((family (srcGlob .viaIR) (Program.legacy P0) none fuel).pay F0 true [] []
    (.local .here) amount).run (locals, s0)

/-- Solidity `a.send(0)`: the call event precedes the environment timeout. -/
theorem payment_timeout : payment 2 =
    (.error (.source .timeout), (locals, { s0 with events := [callA] })) := by rfl

/-- One additional horizon reaches the actual environment answer. -/
theorem payment_answer : payment 3 =
    (.ok (.success []), (locals, { s0 with events := [callA, answer] })) := by rfl

def orderedPair (pipeline : Solidity.Roadmap.Pipeline) :=
  ((family (srcGlob pipeline) (Program.legacy P0) none 5).pair F0 true [] []
    sendA (.unary .not sendB)).run (locals, s0)

/-- Solidity `(a.send(0), !b.send(0))`: legacy reaches the right timeout first. -/
theorem pair_legacy : orderedPair .legacy =
    (.error (.source .timeout), (locals, { s0 with events := [callB] })) := by rfl

/-- Via-IR completes the left call before the right call times out. -/
theorem pair_viaIR : orderedPair .viaIR =
    (.error (.source .timeout), (locals, { s0 with events := [callA, answer, callB] })) := by rfl

/-- Actual decorated internal call refusal survives argument sequencing intact;
the following Boolean argument is never reached. -/
theorem argument_refusal {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let next : Items E [] false .body [] [] := .nil
    let point : Point E [] := ⟨.items (FamilyExamples.calleeGuard E) next,
      [0, 1, 0, 0], [FamilyExamples.calleeDecl], FamilyExamples.calleeGlob G,
      { F with checked := true }, 0, none, none, true⟩
    ((family (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none 9).args
      F true [] [] (.cons (.call FamilyExamples.calleeDecl (by rfl) .nil)
        (.cons (.bool true) .nil))).run (.nil, state) =
      (.error (.refused ⟨[], point, (.nil, state), (.nil, state)⟩), (.nil, state)) := by rfl

/-- The exported pair successor supplies prefixes for the same real call syntax,
under precisely the common open callback induction hypothesis. -/
theorem pair_prefix {first later : Family E0} (h : FamilyEventApprox first later)
    (pipeline : Solidity.Roadmap.Pipeline) (n : Nat) (before : State E0 Ctx) :
    (((Family.successor (srcGlob pipeline) (Program.legacy P0) none n first).pair
      F0 true [] [] sendA (.unary .not sendB)).run before).2.2.events <+:
    (((Family.successor (srcGlob pipeline) (Program.legacy P0) none (n + 1) later).pair
      F0 true [] [] sendA (.unary .not sendB)).run before).2.2.events :=
  (EventExpressions.pair h (srcGlob pipeline) (Program.legacy P0) none n
    F0 true [] [] sendA (.unary .not sendB)).events before

end Solidity.Examples.Source.AssumptionV2EventExpressions

-- Exact transitive audit: reject both additions and removals, not only nonstandard axioms.
open Lean Elab Command in
run_elab do
  let targets := [``Solidity.Source.AssumptionV2.EventExpressions.expression,
    ``Solidity.Source.AssumptionV2.EventExpressions.pair,
    ``Solidity.Source.AssumptionV2.EventExpressions.args,
    ``Solidity.Source.AssumptionV2.EventExpressions.converted,
    ``Solidity.Source.AssumptionV2.EventExpressions.reversed,
    ``Solidity.Source.AssumptionV2.EventExpressions.location,
    ``Solidity.Source.AssumptionV2.EventExpressions.builtin,
    ``Solidity.Source.AssumptionV2.EventExpressions.pay,
    ``Solidity.Examples.Source.AssumptionV2EventExpressions.payment_timeout,
    ``Solidity.Examples.Source.AssumptionV2EventExpressions.payment_answer,
    ``Solidity.Examples.Source.AssumptionV2EventExpressions.pair_legacy,
    ``Solidity.Examples.Source.AssumptionV2EventExpressions.pair_viaIR,
    ``Solidity.Examples.Source.AssumptionV2EventExpressions.argument_refusal,
    ``Solidity.Examples.Source.AssumptionV2EventExpressions.pair_prefix]
  let expected := [``propext, ``Classical.choice, ``Quot.sound]
  for target in targets do
    let dependencies ← collectAxioms target
    unless dependencies.size == expected.length && dependencies.all expected.contains &&
        expected.all dependencies.contains do
      throwError "unexpected exact dependency set for {target}: {dependencies}"
  logInfo m!"event-expression dependency audit: {targets.length} exact standard dependency sets"
