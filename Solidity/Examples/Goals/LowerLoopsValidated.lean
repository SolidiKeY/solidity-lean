import Solidity.Goals.LowerLoopsValidated

/-! Pin for the plan goal `lowerLoopsValidated`. Stated and open: a checker
proving it (proof-carrying comparators, soundness through
`normalFamily_correct`, kernel acceptance of the seven samples) was built and
measured on the lane branch of `ab12-validated-lower-loops` and not kept, being
larger than the per-scenario proofs it replaces (the 3x rule of
docs/audits/direction.md). -/

namespace Solidity.Goals

/--
info: open Solidity.Goals.lowerLoopsValidated ← Solidity.Correctness.Lowering.Validate.lowerLoopsValidated_proof plan ab12-validated-lower-loops
-/
#guard_msgs in
#roadmap_goal lowerLoopsValidated

end Solidity.Goals
