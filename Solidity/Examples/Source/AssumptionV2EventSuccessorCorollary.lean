import Solidity.Source.AssumptionV2.EventApproximation.SuccessorCorollary
import Solidity.Examples.Source.AssumptionV2EventSuccessor

namespace Solidity.Examples.Source.AssumptionV2EventSuccessorCorollary

open Solidity.Source Solidity.Source.AssumptionV2
open Solidity.Source.AssumptionV2.EventSuccessor
open Solidity.Examples.Source.AssumptionV2EventSuccessor (G program sendInvocation)

/-- Instantiate the self-related premise on the existing concrete send model.
Horizon 3 records the call before timing out, and horizon 4 records its answer. -/
theorem assembled_send_self
    (hStatement : StatementArm G program none 2 (family G program none 2) (family G program none 3))
    (hItems : ItemsArm G program none 2 (family G program none 2) (family G program none 3))
    (hLoop : LoopArm G program none 2 (family G program none 2) (family G program none 3))
    (hModifiers : ModifiersArm G program none 2 (family G program none 2) (family G program none 3))
    (ih : FamilyEventApprox (family G program none 2) (family G program none 2)) :
    EventApprox (sendInvocation.run G program none 3) (sendInvocation.run G program none 4) :=
  FamilyEventApprox.run G program none
    (family_step G program none 2 hStatement hItems hLoop hModifiers ih) sendInvocation

end Solidity.Examples.Source.AssumptionV2EventSuccessorCorollary

/-- info: 'Solidity.Source.AssumptionV2.EventSuccessor.family_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.EventSuccessor.family_step

/-- info: 'Solidity.Examples.Source.AssumptionV2EventSuccessorCorollary.assembled_send_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventSuccessorCorollary.assembled_send_self
