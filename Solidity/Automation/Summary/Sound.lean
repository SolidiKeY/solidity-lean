import Solidity.Goals.CallSummarySoundV2
import Solidity.Automation.Summary.Run

namespace Solidity.Automation.Summary

/-- A positive automation verdict supplies its own certificate; all intrinsic call
outcomes are then tied to the actual callee execution, post-state and returns. -/
theorem call_summary_sound : Solidity.Goals.callSummarySound_v2 := by
  intro contracts ps rs finals specs key
  constructor
  · intro certificate
    exact (specs key).call_run_outcomes certificate
  · intro cache verify accepted
    cases h : (cache.check key verify).1 with
    | none => simp only [h] at accepted
    | some verdict =>
      cases verdict with
      | proved certificate => exact (specs key).call_run_outcomes certificate
      | refuted rejected => simp only [h] at accepted

end Solidity.Automation.Summary
