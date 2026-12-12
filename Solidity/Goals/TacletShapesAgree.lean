import Solidity.Tools.Goal
import Solidity.Calculus.TacletShapes.Agree

/-! The plan goal `tacletShapesAgree` (`sk2-taclet-shape-agreement`): "Lean rule
`r` is solkey taclet `t`" as a checked statement.  For every row of the origin
tables and every taclet it claims, the shape parsed from the snapshot's `.key`
text (`TacletShapes.keyShape`: `\find`, each goal's `\replacewith` and `\add`,
the `\varcond` items, the schema variables with their sorts) is the shape
computed from the Lean rule (`TacletShapes.leanShape?`), up to the declared
deviations (`TacletShapes.deviations`), each naming its reason. -/

namespace Solidity.Goals

open Solidity.Goal

/-- Every Lean rule has the shape of every solkey taclet it claims, up to the
declared deviations. -/
@[goal Solidity.TacletShapes.taclet_shapes_agree "sk2-taclet-shape-agreement"]
def tacletShapesAgree : Prop :=
  ∀ row ∈ TacletShapes.rows, ∀ t ∈ row.2.taclets, TacletShapes.agreesAt row.1 t = true

end Solidity.Goals
