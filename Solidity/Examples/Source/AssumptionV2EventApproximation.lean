import Solidity.Source.AssumptionV2.EventApproximation
import Solidity.Source.FailureEvaluatorApprox

namespace Solidity.Examples.Source.AssumptionV2EventApproximation

open Solidity.Source Solidity.Source.AssumptionV2

/-- Use the actual Source Boolean evaluator with its frame, resource plan,
calldata input, and typed guard. Framing the refusal-aware check preserves
event order even when the smaller evaluation times out. -/
theorem framed_guard_events {E Γ} (point : Point E Γ) (n : Nat)
    (before : Solidity.Source.AssumptionV2.State E Γ) :
    let evaluate (fuel : Nat) (expr : RExpr E Γ .bool) : AM E Γ Bool := AM.lift (do
      let .bool value ← getV (← evalE point.global point.frame fuel expr point.plan point.calldataKnown)
      pure value)
    ((AM.frame point.plan (AM.check (evaluate n) point)).run before).2.2.events <+:
      ((AM.frame point.plan (AM.check (evaluate (n + 1)) point)).run before).2.2.events := by
  intro evaluate
  apply EventApprox.events (EventApprox.frame point.plan (EventApprox.check point ?_)) before
  apply EventApprox.lift
  refine Solidity.Source.Approx.bind ?_ fun value => ?_
  · cases config : point.plan with
    | none =>
      simpa only [config] using
        (Solidity.Source.approxAtKnown point.global n).evalE point.calldataKnown point.frame
          point.site.guard.expression
    | some points =>
      simpa only [config] using
        (FailureExecution.PlannedApprox.approxAtKnown point.global (points := points) n).evalE
          point.calldataKnown point.frame point.site.guard.expression
  · refine Solidity.Source.Approx.bind (Solidity.Source.Approx.refl (getV_grow value)) ?_
    intro value
    cases value <;> first | contradiction | exact Solidity.Source.Approx.refl (Solidity.Source.Grow.pure _)

end Solidity.Examples.Source.AssumptionV2EventApproximation
