import Solidity.Tools.GoalPins
import Solidity.Goals.Verifier

/-! Reviewed statement digest row for `Solidity.Goals.Verifier`. Only the taclet-claims component is pinned:
the rows for `verifierFinished`, `calculusSound` and the two intrinsic goals exceed the 120 s cost cap (H12473). -/

#goal_pin Solidity.Goals.storageMemoryTacletsClaimed "H12473" gp_bytes 4 1 215 152 79 136 92 113 79 106 51 4 75 120 90 110
  253 187 116 107 168 233 117 10 237 179 49 58 67 206 29 223 end gp_fuel 48
