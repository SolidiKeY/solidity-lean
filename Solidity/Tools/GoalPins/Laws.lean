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

end Solidity.GoalPins
