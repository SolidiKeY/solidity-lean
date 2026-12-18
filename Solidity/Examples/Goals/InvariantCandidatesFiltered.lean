import Solidity.Goals.InvariantCandidatesFiltered

/-! Pin for the plan goal `invariantCandidatesFiltered`. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.invariantCandidatesFiltered ← Solidity.Houdini.invariant_candidates_filtered plan ag4-houdini-invariants
-/
#guard_msgs in
#roadmap_goal invariantCandidatesFiltered

example : invariantCandidatesFiltered := Solidity.Houdini.invariant_candidates_filtered

end Solidity.Goals
