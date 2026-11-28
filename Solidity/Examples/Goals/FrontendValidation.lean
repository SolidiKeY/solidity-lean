import Solidity.Correctness.Frontend.ValidatorsExercised
namespace Solidity.Examples.Goals.FrontendValidation
open Solidity.Goals
/-- info: open Solidity.Goals.frontendValidatorsExercised ← Solidity.Frontend.validators_exercised plan f1a-frontend-validation-goal -/
#guard_msgs in #roadmap_goal frontendValidatorsExercised
#guard Solidity.Goals.FrontendValidation.validators.length == 269

-- H314 v2 consumers check the additive API; the original goal remains open.
example (node : Lean.Json) (q : Solidity.Frontend.Q)
    (accepted : Solidity.Frontend.constValCanonicalV2 node = some q) :
    Solidity.Interfaces.FrontendValidation.Canonical q :=
  Solidity.Frontend.constValCanonicalV2_sound accepted

example (node : Lean.Json) (q : Solidity.Frontend.Q)
    (accepted : Solidity.Frontend.constVal node = some q)
    (canonical : Solidity.Interfaces.FrontendValidation.Canonical q) :
    Solidity.Frontend.constValCanonicalV2 node = some q :=
  (Solidity.Frontend.constValCanonicalV2_eq_some_iff node q).mpr ⟨accepted, canonical⟩
end Solidity.Examples.Goals.FrontendValidation
