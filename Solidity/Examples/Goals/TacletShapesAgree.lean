import Solidity.Goals.TacletShapesAgree

/-! Pin for the plan goal `tacletShapesAgree`: stated, open until every claimed
taclet agrees with its rule up to a declared deviation. -/

namespace Solidity.Goals

/--
info: open Solidity.Goals.tacletShapesAgree ← Solidity.TacletShapes.taclet_shapes_agree plan sk2-taclet-shape-agreement
-/
#guard_msgs in
#roadmap_goal tacletShapesAgree

/-- The rows the goal ranges over claim exactly the taclets the rule table claims. -/
example : KeyTaclet.all.all (fun t =>
    RuleShapes.claims t == TacletShapes.rows.any fun r => r.2.taclets.contains t) = true := by
  decide +kernel

end Solidity.Goals
