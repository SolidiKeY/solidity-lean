import Solidity.Goals.Verifier

namespace Solidity.Finish

/-- Every storage and memory taclet is claimed by a row of the rule table. -/
theorem storage_memory_taclets_claimed : Solidity.Goals.storageMemoryTacletsClaimed := by
  unfold Solidity.Goals.storageMemoryTacletsClaimed
  decide +kernel

/-- info: 'Solidity.Finish.storage_memory_taclets_claimed' does not depend on any axioms -/
#guard_msgs in #print axioms storage_memory_taclets_claimed

end Solidity.Finish
