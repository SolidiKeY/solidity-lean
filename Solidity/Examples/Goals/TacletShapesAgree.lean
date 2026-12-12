import Solidity.Goals.TacletShapesAgree
import Solidity.Goals.Verifier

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

/-- Every declared deviation is needed: it has a reason, names a row's pair,
each edit changes the compared shape, and the pair disagrees without it. -/
example : TacletShapes.deviations.all TacletShapes.Deviation.needed = true := by decide +kernel

-- The goal is open: the pairs that still disagree, and how, are
-- `TacletShapes.disagreements` (233 of 371 at this writing).  A ratchet,
-- evaluated, not proved: a change that makes one more pair disagree fails here.
#guard TacletShapes.disagreements.length ≤ 233

/-- **First checkpoint**: the storage and memory taclets of the verifier finish
line (`storageMemoryTaclets`) agree with every rule that claims them, up to the
declared deviations (`TacletShapes.deviations`; theirs are
`storageMemoryDeviations`), by kernel evaluation.  Each of the twelve is
claimed (`Solidity.Finish.storage_memory_taclets_claimed`), so none holds
vacuously. -/
theorem storageMemoryTaclets_shapes_agree :
    ∀ row ∈ TacletShapes.rows, ∀ t ∈ row.2.taclets, t ∈ storageMemoryTaclets →
      TacletShapes.agreesAt row.1 t = true := by
  have h : TacletShapes.rows.all (fun row => row.2.taclets.all fun t =>
      !storageMemoryTaclets.contains t || TacletShapes.agreesAt row.1 t) = true := by
    decide +kernel
  intro row hrow t ht hs
  have := List.all_eq_true.1 (List.all_eq_true.1 h row hrow) t ht
  simpa [List.elem_eq_mem, hs] using this

/-- info: 'Solidity.Goals.storageMemoryTaclets_shapes_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms storageMemoryTaclets_shapes_agree

end Solidity.Goals
