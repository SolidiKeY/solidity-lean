import Solidity.Finish.Assembly
import Solidity.Correctness.Panic.Main
import Solidity.Semantics.Surface.Lower

/-! The finish line, conditional on the typed loop lowering. Not a finish claim: both
hypotheses of the theorem below are open. -/

namespace Solidity.Finish

/-- **Conditional**: `projectFinished` from two hypotheses, neither available yet.
`loops`, the correctness of the typed loop lowering, is for `ss4e-surface-lower-assembly`
to discharge. `bind` leads from it to the frozen goal `lowerLoopsCorrect`, which is
`Unstated`; it is available only after the user's decision to bind that goal and the
re-point in `fl-project-finished`. -/
theorem project_finished_of_surface_loops
    (bind : Solidity.LowerLoopsCorrect → Solidity.Goals.lowerLoopsCorrect)
    (loops : Solidity.LowerLoopsCorrect) : Solidity.Goals.projectFinished :=
  project_finished_of_open (bind loops) Solidity.Semantics.run_panic_codes

/--
info: 'Solidity.Finish.project_finished_of_surface_loops' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms project_finished_of_surface_loops

end Solidity.Finish
