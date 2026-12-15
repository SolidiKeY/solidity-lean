import Solidity.Calculus.TacletShapes.Key
import Solidity.Calculus.TacletShapes.Lean
import Solidity.Goals.Verifier

/-! Checks of the taclet shapes for plan step `sk2-taclet-shape-agreement`: the shapes
parsed from the `.key` text so far are those of the first checkpoint, and every rule
that claims one of its taclets has a shape derived from its `dl{ … }` line. -/

namespace Solidity.TacletShapes

/-- The parsed shapes are the checkpoint's taclets (`storageMemoryTaclets`), in order. -/
example : List.map (·.1) keyShapes = Goals.storageMemoryTaclets := by decide +kernel

/-- Every row that claims a checkpoint taclet has a derived shape. -/
example : rows.all (fun r => !r.2.taclets.any Goals.storageMemoryTaclets.contains ||
    (leanShape? r.1).isSome) = true := by decide +kernel

end Solidity.TacletShapes
