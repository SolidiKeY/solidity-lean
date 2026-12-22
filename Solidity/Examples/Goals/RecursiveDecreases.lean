import Solidity.Calculus.TotalRecursion.Goal

/-! Pin for the plan goal `recursiveDecreases`. -/

-- On one line: the heartbeat ratchet files a guarded command under its own line, and
-- `proved` makes this one walk the proof's axioms, which `open` did not.
/--
info: proved Solidity.Goals.recursiveDecreases ← Solidity.TotalRecursion.recursive_decreases plan dv3-recursive-decreases
-/
#guard_msgs in #roadmap_goal Solidity.Goals.recursiveDecreases

example : Solidity.Goals.recursiveDecreases := Solidity.TotalRecursion.recursive_decreases

/-- info: 'Solidity.TotalRecursion.recursive_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.TotalRecursion.recursive_decreases
