import Solidity.Tools.Goal

/-! The plan goal `soundnessRedTeam` (`rt-soundness-red-team`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Soundness.red_team "rt-soundness-red-team"]
def soundnessRedTeam : Prop := Unstated

end Solidity.Goals
