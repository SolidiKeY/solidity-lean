import Solidity.Goals.OffCriticalPath
import Solidity.Controls.OffPath

/-! Pin for the plan goal `controlsOffCriticalPath`. -/

namespace Solidity.Goals

example : controlsOffCriticalPath := Solidity.Controls.off_critical_path

-- Fresh filesystem validation is separate from the kernel proof and must not be
-- replaced by a cached build: metadata reads do not add Lake dependencies.
#check_controls_imports Solidity.Controls.Source.snapshot

/--
info: proved Solidity.Goals.controlsOffCriticalPath ← Solidity.Controls.off_critical_path plan t2-controls-off-path
-/
#guard_msgs in
#roadmap_goal controlsOffCriticalPath

/-- info: 'Solidity.Controls.off_critical_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Controls.off_critical_path

end Solidity.Goals
