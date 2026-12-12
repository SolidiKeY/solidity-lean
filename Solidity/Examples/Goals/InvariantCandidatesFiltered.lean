import Solidity.Goals.InvariantCandidatesFiltered

/-! Pin for the plan goal `invariantCandidatesFiltered`. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.invariantCandidatesFiltered ← Solidity.Houdini.invariant_candidates_filtered plan ag4-houdini-invariants
-/
#guard_msgs in
#roadmap_goal invariantCandidatesFiltered

example : invariantCandidatesFiltered := Solidity.Houdini.invariant_candidates_filtered

/-- info: 'Solidity.Houdini.invariant_candidates_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Houdini.invariant_candidates_filtered

end Solidity.Goals
