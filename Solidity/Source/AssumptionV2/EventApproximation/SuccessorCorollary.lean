import Solidity.Source.AssumptionV2.EventApproximation.Successor
import Solidity.Source.AssumptionV2.EventApproximation.Family

namespace Solidity.Source.AssumptionV2.EventSuccessor

/-- The sealed successor theorem yields the original self-related corollary.
The already established closed-family comparison supplies the adjacent fact. -/
theorem family_step {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat)
    (hStatement : StatementArm G program plan n (family G program plan n) (family G program plan (n + 1)))
    (hItems : ItemsArm G program plan n (family G program plan n) (family G program plan (n + 1)))
    (hLoop : LoopArm G program plan n (family G program plan n) (family G program plan (n + 1)))
    (hModifiers : ModifiersArm G program plan n (family G program plan n) (family G program plan (n + 1)))
    (_ih : FamilyEventApprox (family G program plan n) (family G program plan n)) :
    FamilyEventApprox (family G program plan (n + 1)) (family G program plan (n + 2)) :=
  successor G program plan n (ClosedEventHorizon.actualAdjacent G program plan n)
    hStatement hItems hLoop hModifiers

end Solidity.Source.AssumptionV2.EventSuccessor
