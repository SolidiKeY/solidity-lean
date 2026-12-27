import Solidity.Finish.SurfaceLoops
import Solidity.Semantics.Surface.LowerCorrect

/-! The seven-component finish line with the typed surface loop translation (H13895).
`projectFinished` does not yet cover the loop translation used by the verifier.
Switching the verifier to the typed translation remains a separate open task. -/

namespace Solidity.Finish

theorem project_finished : Solidity.Goals.projectFinished :=
  project_finished_of_surface_loops (fun h => h) Solidity.XProg.lowerLoops_correct

/--
info: 'Solidity.Finish.project_finished' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms project_finished

end Solidity.Finish
