import Solidity.Tools.GoalPins.ObservedCorrect

/-- info: proved Solidity.Goals.goalPinsCorrectObserved ← Solidity.GoalPins.observed_correct plan gp-observed-snapshot-laws -/
#guard_msgs in
#roadmap_goal Solidity.Goals.goalPinsCorrectObserved

/-- info: open Solidity.Goals.goalPinsCorrect ← Solidity.GoalPins.correct plan gp-goal-pins -/
#guard_msgs in
#roadmap_goal Solidity.Goals.goalPinsCorrect

open Lean Elab Command in
run_elab do
  let dependencies ← collectAxioms ``Solidity.GoalPins.observed_correct
  unless dependencies.all (fun name =>
      [``propext, ``Classical.choice, ``Quot.sound].contains name) do
    throwError "unexpected logical dependencies: {dependencies}"
