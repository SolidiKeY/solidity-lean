import Solidity.Goals.Verifier

/-! The verifier finish line's third component, `storageMemoryTacletsClaimed`: each
storage and memory taclet is claimed by a row of the rule table
(`RuleShapes.storageOrigins`, `RuleShapes.memoryOrigins`). -/

namespace Solidity.Finish

/-- **Every storage and memory taclet is claimed** by a row of the rule table.
For example `carol.account = david.account;`, solkey's
`memoryFieldWriteCaptureSrc`, is claimed by the ported rule of that name. -/
theorem storage_memory_taclets_claimed : Solidity.Goals.storageMemoryTacletsClaimed := by
  unfold Solidity.Goals.storageMemoryTacletsClaimed
  decide +kernel

/- Within the standard three (propext, Classical.choice, Quot.sound): the kernel
decides the list, so the proof uses none of them. -/
/-- info: 'Solidity.Finish.storage_memory_taclets_claimed' does not depend on any axioms -/
#guard_msgs in #print axioms storage_memory_taclets_claimed

end Solidity.Finish
