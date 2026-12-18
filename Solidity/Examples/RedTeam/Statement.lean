import Solidity.Soundness.RedTeam.Closed

/-! # Red-team corpus closure, re-checked from the examples

The statement of `Solidity.Goals.soundnessRedTeam` (decision H7150, corpus closure) and its data
live in `Soundness/RedTeam.lean`, its proof `Solidity.Soundness.red_team` in
`Soundness/RedTeam/Closed.lean`.  This module re-runs the census over the corpus it imports and
the standard-axiom audit of the proof. -/

namespace Solidity.Examples.RedTeam.Statement

/-- info: 42 covered, 13 uncovered, 55 modules -/
#guard_msgs in #red_team_census

-- The standard-axiom audit: the proof depends on Lean's three logical axioms only.
open Lean Elab Command in
run_elab do
  let dependencies ← collectAxioms ``Solidity.Soundness.red_team
  unless dependencies.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "unexpected logical dependencies: {dependencies}"

end Solidity.Examples.RedTeam.Statement
