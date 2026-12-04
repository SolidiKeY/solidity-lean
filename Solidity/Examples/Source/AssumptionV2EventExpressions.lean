import Solidity.Source.AssumptionV2.EventApproximation.Expressions
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Source.AssumptionV2EventExpressions
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.SemanticsExamples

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
  ((family (G0 .viaIR) (Program.legacy P0) none fuel).pay F0 true [] []
    (.local .here) amount).run (locals, s0)

/-- Solidity `a.send(0)`: the call event precedes the environment timeout. -/
theorem payment_timeout : payment 2 =
    (.error (.source .timeout), (locals, { s0 with events := [callA] })) := by rfl

/-- One additional horizon reaches the actual environment answer. -/
theorem payment_answer : payment 3 =
    (.ok (.success []), (locals, { s0 with events := [callA, answer] })) := by rfl

def orderedPair (pipeline : Solidity.Roadmap.Pipeline) :=
  ((family (G0 pipeline) (Program.legacy P0) none 5).pair F0 true [] []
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
    (((Family.successor (G0 pipeline) (Program.legacy P0) none n first).pair
      F0 true [] [] sendA (.unary .not sendB)).run before).2.2.events <+:
    (((Family.successor (G0 pipeline) (Program.legacy P0) none (n + 1) later).pair
      F0 true [] [] sendA (.unary .not sendB)).run before).2.2.events :=
  (EventExpressions.pair h (G0 pipeline) (Program.legacy P0) none n
    F0 true [] [] sendA (.unary .not sendB)).events before

end Solidity.Examples.Source.AssumptionV2EventExpressions

/-- info: 'Solidity.Source.AssumptionV2.EventExpressions.expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Source.AssumptionV2.EventExpressions.expression

/-- info: 'Solidity.Source.AssumptionV2.EventExpressions.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Source.AssumptionV2.EventExpressions.pair

/-- info: 'Solidity.Source.AssumptionV2.EventExpressions.args' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Source.AssumptionV2.EventExpressions.args

/-- info: 'Solidity.Source.AssumptionV2.EventExpressions.converted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Source.AssumptionV2.EventExpressions.converted

/-- info: 'Solidity.Source.AssumptionV2.EventExpressions.reversed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Source.AssumptionV2.EventExpressions.reversed

/-- info: 'Solidity.Source.AssumptionV2.EventExpressions.location' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Source.AssumptionV2.EventExpressions.location

/-- info: 'Solidity.Source.AssumptionV2.EventExpressions.builtin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Source.AssumptionV2.EventExpressions.builtin

/-- info: 'Solidity.Source.AssumptionV2.EventExpressions.pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Source.AssumptionV2.EventExpressions.pay

/-- info: 'Solidity.Examples.Source.AssumptionV2EventExpressions.payment_timeout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Examples.Source.AssumptionV2EventExpressions.payment_timeout

/-- info: 'Solidity.Examples.Source.AssumptionV2EventExpressions.payment_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Examples.Source.AssumptionV2EventExpressions.payment_answer

/-- info: 'Solidity.Examples.Source.AssumptionV2EventExpressions.pair_legacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Examples.Source.AssumptionV2EventExpressions.pair_legacy

/-- info: 'Solidity.Examples.Source.AssumptionV2EventExpressions.pair_viaIR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Examples.Source.AssumptionV2EventExpressions.pair_viaIR

/-- info: 'Solidity.Examples.Source.AssumptionV2EventExpressions.argument_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Examples.Source.AssumptionV2EventExpressions.argument_refusal

/-- info: 'Solidity.Examples.Source.AssumptionV2EventExpressions.pair_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Examples.Source.AssumptionV2EventExpressions.pair_prefix
