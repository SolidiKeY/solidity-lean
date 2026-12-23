import Solidity.Soundness.RedTeam.Closed

/-! # Red-team corpus closure, re-checked from the examples

The statement of `Solidity.Goals.soundnessRedTeam` and its data live in `Soundness/RedTeam.lean`,
its proof `Solidity.Soundness.red_team` in `Soundness/RedTeam/Closed.lean`. -/

namespace Solidity.Examples.RedTeam.Statement

/-- info: 42 covered, 13 uncovered, 55 modules -/
#guard_msgs in #red_team_census

open Lean Elab Command in
run_elab do
  let dependencies ← collectAxioms ``Solidity.Soundness.red_team
  unless dependencies.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "unexpected logical dependencies: {dependencies}"

end Solidity.Examples.RedTeam.Statement
