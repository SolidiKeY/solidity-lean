import Solidity.Tools.GoalPins
import Solidity.Goals.Headline
import Solidity.Goals.Endpoint
import Solidity.Goals.Hash
import Solidity.Goals.Taclets
import Solidity.Goals.Total

/-! Probe of `Solidity.GoalPins.digest` on stated finish components: each probe fails
unless the digest is 32 bytes. The bytes are neither printed nor pinned, so a statement
change does not break this file. Components whose digest exhausts the fuel are left out
until the traversal is re-cut. -/

namespace Solidity.Examples.GoalPins.Probe
open Lean Elab Command

/-- Graph-depth fuel for every probe; 22 is the smallest that suffices today. -/
def probeFuel : Nat := 24

/-- Fail unless `name` digests to 32 bytes within `probeFuel`. -/
def probe (name : Lean.Name) : CommandElabM Unit := do
  match Solidity.GoalPins.digest (← getEnv) probeFuel name with
  | .ok bytes =>
    unless bytes.length == 32 do
      throwError "goal pin probe: {name} digest has {bytes.length} bytes"
  | .error err =>
    throwError "goal pin probe: {name}: {Solidity.GoalPins.errorLabel err}"

run_cmd probe ``Solidity.Goals.tacletsPartitioned

end Solidity.Examples.GoalPins.Probe
