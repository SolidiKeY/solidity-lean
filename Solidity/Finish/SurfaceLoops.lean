import Solidity.Finish.Assembly
import Solidity.Correctness.Panic.Main
import Solidity.Semantics.Surface.Lower

/-! The finish line from the typed loop lowering; `Solidity/Finish.lean` supplies both
hypotheses. -/

namespace Solidity.Finish

/-- `projectFinished` from the correctness of the typed loop lowering (`loops`) and the
step from it to the goal `lowerLoopsCorrect` (`bind`). -/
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
