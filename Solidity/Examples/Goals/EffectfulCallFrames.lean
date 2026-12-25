import Solidity.Goals.EffectfulCallFrames
import Solidity.Calculus.CallFrames.Main

/-! Pin for the plan goal `effectfulCallFrames`. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.effectfulCallFrames ← Solidity.CallFrames.effectful_call_frames plan dv1-effectful-call-frames
-/
#guard_msgs in
#roadmap_goal effectfulCallFrames

end Solidity.Goals

example : Solidity.Goals.effectfulCallFrames := Solidity.CallFrames.effectful_call_frames

/-- info: 'Solidity.CallFrames.effectful_call_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.CallFrames.effectful_call_frames
