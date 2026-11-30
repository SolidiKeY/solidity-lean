import Solidity.Tools.GoalPins.Check
import Solidity.Tools.GoalPins.Decode
import Solidity.Tools.GoalPins.EncodeDerive

open Solidity.Goals Solidity.Goals.GoalPinSpecV2

namespace Solidity.GoalPins

/-- Executable goal-pin operations, with current checks bound to the observed snapshot. -/
def operations : GoalPinSpecV2.Operations where
  decode := Decode.decode
  recompute := recompute
  check := Check.check
  current := fun fuel manifest pins => do
    let snapshot ← readSnapshot
    match snapshot with
    | .error err => pure (.error err)
    | .ok s => pure (Check.check s fuel manifest pins)
  rawCurrent := fun fuel manifest rows => do
    match Decode.decode rows with
    | .error err => pure (.error err)
    | .ok pins => do
      let snapshot ← readSnapshot
      match snapshot with
      | .error err => pure (.error err)
      | .ok s => pure (Check.check s fuel manifest pins)

/-- The executable operations refine the independent goal-pin graphs and encoding laws. -/
theorem correct : Solidity.Goals.goalPinsCorrect :=
  ⟨operations, {
    decode_exact := Decode.decode_exact
    raw_current_route := fun _ _ _ => rfl
    recompute_exact := recompute_exact
    check_exact := fun s fuel manifest pins output _ =>
      Check.check_exact s fuel manifest pins output
    current_route := fun _ _ _ => rfl
    graph_deterministic := graph_deterministic
    check_deterministic := Check.check_graph_deterministic
    budget_adequate := graph_budget_adequate
    supported_complete := supported_complete
    correct_pins_complete := fun s manifest pins _ =>
      Check.correct_pins_complete s manifest pins
    success_encodes := Encode.success_encodes
    collision_boundary := fun _ _ _ _ _ _ boundary digestEq =>
      collision_boundary _ _ boundary digestEq }⟩

end Solidity.GoalPins
