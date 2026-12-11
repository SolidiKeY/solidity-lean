import Solidity.Correctness.Frontend.ValidatorsExercised
namespace Solidity.Examples.Goals.FrontendValidation
open Solidity.Goals
/-- info: proved Solidity.Goals.frontendValidatorsExercised ← Solidity.Frontend.validators_exercised plan f1a-frontend-validation-goal -/
#guard_msgs in #roadmap_goal frontendValidatorsExercised
#guard Solidity.Goals.FrontendValidation.validators.length == 269
example : Solidity.Goals.frontendValidatorsExercised := Solidity.Frontend.validators_exercised
/-- info: 'Solidity.Frontend.validators_exercised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Frontend.validators_exercised
end Solidity.Examples.Goals.FrontendValidation
