import Solidity.Goals.CallSummarySound
import Solidity.Automation.Summary.Run

/-! Pin for the plan goal `callSummarySound`. -/

namespace Solidity.Goals

/--
info: unstated Solidity.Goals.callSummarySound ← Solidity.Automation.Summary.call_summary_sound plan vu4-modular
-/
#guard_msgs in
#roadmap_goal callSummarySound

end Solidity.Goals

/-- info: 'Solidity.Automation.Summary.Specification.call_run_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Automation.Summary.Specification.call_run_outcomes
