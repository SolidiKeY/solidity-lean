import Solidity.Tools.Goal
import Solidity.Soundness.RedTeam

/-! The plan goal `soundnessRedTeam` (`rt-soundness-red-team`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal

/-- Red-team corpus closure (decision H7150): every catalogued red-team finding holds its exact
expected outcome, the conjunction of the types of its named witness theorems
(`Solidity.Soundness.RedTeam.catalogue`).  A regression ratchet that pins the known defects, not a
general soundness claim: a fix that removes a defect changes its witness and so this statement. -/
@[goal Solidity.Soundness.red_team "rt-soundness-red-team"]
def soundnessRedTeam : Prop := Solidity.Soundness.RedTeam.RedTeamCorpusClosed

end Solidity.Goals
