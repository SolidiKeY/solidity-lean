import Solidity.Calculus.GhostState.Goal

/-! Checks for the plan goal `ghostErasure`: the pin and its axioms. -/

namespace Solidity.Examples.Goals.GhostErasure

open Solidity.GhostState

example : Solidity.Goals.ghostErasure := ghost_erasure

-- On one line: the heartbeat ratchet files a guarded command under its own line, and
-- `proved` makes this one walk the proof's axioms, which `open` did not.
/--
info: proved Solidity.Goals.ghostErasure ← Solidity.GhostState.ghost_erasure plan dv5-ghost-state
-/
#guard_msgs in #roadmap_goal Solidity.Goals.ghostErasure

/--
info: 'Solidity.GhostState.ghost_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ghost_erasure

end Solidity.Examples.Goals.GhostErasure
