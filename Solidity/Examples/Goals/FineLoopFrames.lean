import Solidity.Calculus.LoopFrames.Sound

/-- info: proved Solidity.Goals.fineLoopFrames ← Solidity.LoopFrames.fineLoopFrames_sound plan dv2-fine-loop-frames -/
#guard_msgs in
#roadmap_goal Solidity.Goals.fineLoopFrames

open Lean Elab Command in
run_elab do
  let dependencies ← collectAxioms ``Solidity.LoopFrames.fineLoopFrames_sound
  unless dependencies.all (fun name =>
      [``propext, ``Classical.choice, ``Quot.sound].contains name) do
    throwError "unexpected logical dependencies: {dependencies}"
