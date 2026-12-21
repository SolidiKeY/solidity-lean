import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.SegmentEventHorizon

open Solidity.Source Solidity.Source.SemanticsExamples
open Solidity.Correctness.Lowering.Total.LoopExhaustionReference

private abbrev PaymentCtx : RCtx := [.address true, .address true, .int IntTy.u256]

private def paymentLocals : Locals E0.layout PaymentCtx :=
  .cons (.address (addr 9)) (.cons (.address (addr 10)) (.cons (.int 0 (by decide)) .nil))

private def paymentAmount : RExpr E0 PaymentCtx (.int IntTy.u256) := .local (.there (.there .here))

private def firstPayment : RItems E0 [] false .body PaymentCtx PaymentCtx :=
  .stmt (.expr (.send (.local .here) paymentAmount)) .nil

private def secondPayment : RItems E0 [] false .body PaymentCtx PaymentCtx :=
  .stmt (.expr (.send (.local (.there .here)) paymentAmount)) .nil

private def paymentSegments : Items E0 [] false .body PaymentCtx PaymentCtx :=
  .thenLegacy firstPayment (.thenLegacy secondPayment (.assume "after payments" (.bool false) (.legacy .nil)))

private def paymentRun (fuel : Nat) :=
  run (G0 .viaIR) F0 fuel 0 none paymentSegments paymentLocals (.nil, s0) none true

private def firstCall : Solidity.Roadmap.Event := .call (addr 9) (word 0) [] false
private def secondCall : Solidity.Roadmap.Event := .call (addr 10) (word 0) [] false
private def answer : Solidity.Roadmap.Event := .answer (.success []) none

/-- Two actual sends and a false guard distinguish a timeout with an unfinished
call, completed event recording, and a stable refusal with full evidence. -/
theorem segment_timeout_prefix_and_refusal :
    TimedOut (paymentRun 7) ∧ Exhausted (paymentRun 8) ∧
    (paymentRun 7).2.2.events <+: (paymentRun 8).2.2.events ∧
    (paymentRun 7).2.2.events ≠ (paymentRun 8).2.2.events ∧
    snapshot (paymentRun 8) = snapshot (paymentRun 9) := by
  have timeout : TimedOut (paymentRun 7) := rfl
  have exhaustion : Exhausted (paymentRun 8) := ⟨_, rfl⟩
  have firstEvents : (paymentRun 7).2.2.events = [firstCall, answer, secondCall] := rfl
  have laterEvents : (paymentRun 8).2.2.events = [firstCall, answer, secondCall, answer] := rfl
  have strict : (paymentRun 7).2.2.events ≠ (paymentRun 8).2.2.events := by
    rw [firstEvents, laterEvents]
    intro same
    have lengths := congrArg List.length same
    cases lengths
  have prefixEvents := run_events_prefix (G0 .viaIR) F0 7 8 0 none paymentSegments
    paymentLocals (.nil, s0) none true [] (by decide)
  have stable := run_eventBelow (G0 .viaIR) F0 8 9 0 none paymentSegments
    paymentLocals (.nil, s0) none true [] (by decide)
  refine ⟨timeout, exhaustion, prefixEvents, strict, ?_⟩
  refine stable.resolve_left fun timed => ?_
  rcases exhaustion with ⟨receipt, refused⟩
  have same := refused.symm.trans timed.1
  cases same

#print axioms segment_timeout_prefix_and_refusal

end Solidity.Examples.Lowering.Total.ExecutionObservation.SegmentEventHorizon
