import Solidity.Tools.GoalPins.Correct

/-! Checks for `Solidity/Tools/GoalPins/Correct.lean`: every `Laws` field except the stated
`check_exact` holds for `operations`, using only the standard axioms. `goalPinsCorrect` stays open. -/

open Solidity.Goals Solidity.Goals.GoalPinSpecV2

example (h : ∀ snapshot fuel manifest pins output, ObservedSnapshot snapshot →
      Solidity.GoalPins.operations.check snapshot fuel manifest pins = output ↔
        CheckGraph snapshot manifest pins fuel output) :
    Laws Solidity.GoalPins.operations :=
  Solidity.GoalPins.laws_of_check_exact h

/-- info: 'Solidity.GoalPins.laws_of_check_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.GoalPins.laws_of_check_exact
/-- info: 'Solidity.GoalPins.operations_check_exact_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.GoalPins.operations_check_exact_observed
