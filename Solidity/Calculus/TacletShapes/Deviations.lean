import Solidity.Calculus.TacletShapes.Deviation

/-!
# The declared deviations

Every difference between a Lean rule and a solkey taclet it claims that
`Solidity.Goals.tacletShapesAgree` accepts, with its reason.  A pair with no
entry must agree as it stands.
-/

namespace Solidity.TacletShapes

/-- The declared deviations. -/
def deviations : List Deviation := []

end Solidity.TacletShapes
