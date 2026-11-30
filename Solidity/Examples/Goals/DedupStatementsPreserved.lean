import Solidity.Dedup.Preserved

/-! Pin for the plan goal `dedupStatementsPreserved`. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.dedupStatementsPreserved ← Solidity.Dedup.statements_preserved plan t3-dedup-rollout
-/
#guard_msgs in
#roadmap_goal dedupStatementsPreserved

/-- info: 'Solidity.Dedup.statements_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Dedup.statements_preserved

end Solidity.Goals
