import Solidity.Calculus.CallPatterns.Sound

/-- info: proved Solidity.Goals.externalCallPatterns ← Solidity.CallPatterns.externalCallPatterns_sound plan xc1-external-call-patterns -/
#guard_msgs in
#roadmap_goal Solidity.Goals.externalCallPatterns

open Lean Elab Command in
run_elab do
  let dependencies ← collectAxioms ``Solidity.CallPatterns.externalCallPatterns_sound
  unless dependencies.all (fun name =>
      [``propext, ``Classical.choice, ``Quot.sound].contains name) do
    throwError "unexpected logical dependencies: {dependencies}"
