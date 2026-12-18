-- Import the proof directly so this standalone check pins the proved goal.
import Solidity.Soundness.RedTeam.Closed

/-! Pin for the plan goal `soundnessRedTeam`. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.soundnessRedTeam ← Solidity.Soundness.red_team plan rt-soundness-red-team
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.soundnessRedTeam

end Solidity.Goals
