import Solidity.Goals.CleanTailFlowCheck
import Solidity.Typing.CleanTailFlow.Sound

/-! Pin for the plan goal `cleanTailFlowCheck`.

`#roadmap_goal` stands on its own line: the heartbeat recorder files it under
that line, and turning `open` to `proved` makes it walk the proof's axioms. -/

/--
info: proved Solidity.Goals.cleanTailFlowCheck ← Solidity.CleanTailFlow.clean_tail_flow_check plan ct1a-clean-tail-flow-analysis
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.cleanTailFlowCheck

example : Solidity.Goals.cleanTailFlowCheck := fun P =>
  Solidity.CleanTailFlow.clean_tail_flow_check P

/-- info: 'Solidity.CleanTailFlow.clean_tail_flow_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.CleanTailFlow.clean_tail_flow_check
