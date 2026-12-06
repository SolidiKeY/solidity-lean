import Solidity.Tools.GoalPins.Correct

/-! Checks for `Solidity/Tools/GoalPins/Correct.lean`: every `Laws` field except the stated
`check_exact` holds for `operations`, using only the standard axioms. `goalPinsCorrect` stays open. -/

open Solidity.Goals Solidity.Goals.GoalPinSpecV2

example (h : ∀ snapshot fuel manifest pins output, ObservedSnapshot snapshot →
      Solidity.GoalPins.operations.check snapshot fuel manifest pins = output ↔
        CheckGraph snapshot manifest pins fuel output) :
    Laws Solidity.GoalPins.operations :=
  Solidity.GoalPins.laws_of_check_exact h

-- Reject any dependency outside Lean's three standard logical axioms.
open Lean Elab Command in
run_elab do
  for target in [``Solidity.GoalPins.laws_of_check_exact,
      ``Solidity.GoalPins.operations_check_exact_observed] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"
