import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Source.StmtProgress
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.LegacySplice

open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.SemanticsExamples
open Solidity.Source.LegacySplice

private abbrev PaymentCtx : RCtx := [.address true, .address true, .int IntTy.u256]
private def paymentLocals : Locals E0.layout PaymentCtx :=
  .cons (.address (addr 9)) (.cons (.address (addr 10)) (.cons (.int 0 (by decide)) .nil))
private def paymentAmount : RExpr E0 PaymentCtx (.int IntTy.u256) := .local (.there (.there .here))
private def firstPayment : RItems E0 [] false .body PaymentCtx PaymentCtx :=
  .stmt (.expr (.send (.local .here) paymentAmount)) .nil
private def secondPayment : RItems E0 [] false .body PaymentCtx PaymentCtx :=
  .stmt (.expr (.send (.local (.there .here)) paymentAmount)) .nil
private def firstCall : Solidity.Roadmap.Event := .call (addr 9) (word 0) [] false
private def secondCall : Solidity.Roadmap.Event := .call (addr 10) (word 0) [] false
private def answer : Solidity.Roadmap.Event := .answer (.success []) none

private def recursivePaymentResult :=
  ((family (G0 .viaIR) (Program.legacy (G0 .viaIR).prog) none 6).items F0 true [] [] 0 none
    (.legacy (legacySplice firstPayment secondPayment)) paymentLocals).run (.nil, s0)

private def segmentedPaymentResult :=
  Solidity.Correctness.Lowering.Total.LoopExhaustionReference.run (G0 .viaIR) F0 7 0 none
    (.thenLegacy firstPayment (.legacy secondPayment)) paymentLocals (.nil, s0) none true

private theorem recursivePaymentTimeout :
    recursivePaymentResult.1 = .error (.source .timeout) ∧
      recursivePaymentResult.2.2.events = [firstCall, answer, secondCall] := by
  have actual : recursivePaymentResult = AM.inject
      ((execItems (G0 .viaIR) F0 6 0 none (legacySplice firstPayment secondPayment) paymentLocals none true).run
        (.nil, s0)) := family_items_legacy_run (G0 .viaIR) F0 6 0 none none true [] [] [] []
          (legacySplice firstPayment secondPayment) paymentLocals (.nil, s0)
  rw [actual]
  exact ⟨rfl, rfl⟩

private theorem segmentedPaymentEvents :
    segmentedPaymentResult.2.2.events = [firstCall, answer, secondCall, answer] := by
  rfl

/-- A real two-send execution times out after the second call and before its answer. -/
theorem timeoutPaymentStrictPrefix :
    recursivePaymentResult.1 = .error (.source .timeout) ∧
    recursivePaymentResult.2.2.events <+: segmentedPaymentResult.2.2.events ∧
    recursivePaymentResult.2.2.events ≠ segmentedPaymentResult.2.2.events := by
  have comparison := recursiveEventApprox (G0 .viaIR) F0 0 none none true
    firstPayment secondPayment 6 paymentLocals (.nil, s0) [] [] [] [] []
  have short := recursivePaymentTimeout
  have long := segmentedPaymentEvents
  have strict : recursivePaymentResult.2.2.events ≠ segmentedPaymentResult.2.2.events := by
    rw [short.2, long]
    intro same
    have count := congrArg List.length same
    cases count
  refine ⟨short.1, ?_, strict⟩
  rcases comparison with incomplete | equal
  · exact incomplete.2
  · exact (strict (congrArg (fun p => p.2.2.events) equal).symm).elim

private def returnPrefix : RItems E0 [] false .body [] [] := .stmt (.ret rfl) .nil
private def returnTail : RItems E0 [] false .body [] [] := .stmt .skip .nil
private def returnSegment :=
  Solidity.Correctness.Lowering.Total.LoopExhaustionReference.run (G0 .viaIR) F0 3 0 none
    (.thenLegacy returnPrefix (.legacy returnTail)) .nil (.nil, s0) none true
private def returnRecursive :=
  ((family (G0 .viaIR) (Program.legacy (G0 .viaIR).prog) none 3).items F0 true [] [] 0 none
    (.legacy (legacySplice returnPrefix returnTail)) .nil).run (.nil, s0)

/-- Both nonempty typed lists retain an abrupt return and the complete state. -/
theorem abruptReturnCompletion :
    returnSegment = (.ok (.ret .nil), (.nil, s0)) ∧
    returnRecursive = (.ok (.ret .nil), (.nil, s0)) := by
  refine ⟨rfl, ?_⟩
  have actual := family_items_legacy_run (G0 .viaIR) F0 3 0 none none true [] [] [] []
    (legacySplice returnPrefix returnTail) .nil (.nil, s0)
  change returnRecursive = _ at actual
  rw [actual]
  rfl

#print axioms timeoutPaymentStrictPrefix
#print axioms abruptReturnCompletion

end Solidity.Examples.Lowering.Total.ExecutionObservation.LegacySplice
