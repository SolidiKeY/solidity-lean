import Solidity.Tools.GoalPins.Split
import Solidity.Goals.Headline
import Solidity.Goals.Endpoint
import Solidity.Goals.Hash
import Solidity.Goals.Taclets
import Solidity.Goals.Total

/-! Probe of the goal-pin digests on the stated finish components: each probe fails
unless the digest is 32 bytes. The bytes are neither printed nor pinned, so a statement
change does not break this file. The reference digest (`Solidity.GoalPins.digest`)
builds one canonical tree per goal and is affordable only for `tacletsPartitioned`; the
split digest (`Solidity.GoalPins.Split.digest`, H2437) covers all five. -/

namespace Solidity.Examples.GoalPins.Probe
open Lean Elab Command

/-- Graph-depth fuel of the reference digest; 21 is the smallest that suffices today. -/
def probeFuel : Nat := 24

/-- Per-component fuel of the split digest; 112 suffices today (`Loops.Demand`). -/
def splitFuel : Nat := 128

/-- Bound on the split components after the root; the largest goal has 870 today. -/
def splitLimit : Nat := 4096

/-- Fail unless a digest is 32 bytes. -/
def expect (name : Lean.Name) : Except Solidity.Goals.GoalPinSpecV2.Error (List Nat) →
    CommandElabM Unit
  | .ok bytes =>
    unless bytes.length == 32 do
      throwError "goal pin probe: {name} digest has {bytes.length} bytes"
  | .error err => throwError "goal pin probe: {name}: {Solidity.GoalPins.errorLabel err}"

/-- Fail unless `name` has a 32-byte reference digest within `probeFuel`. -/
def probe (name : Lean.Name) : CommandElabM Unit := do
  expect name (Solidity.GoalPins.digest (← getEnv) probeFuel name)

/-- Fail unless `name` has a 32-byte split digest within `splitFuel` and `splitLimit`. -/
def probeSplit (name : Lean.Name) : CommandElabM Unit := do
  expect name (Solidity.GoalPins.Split.digest (← getEnv) splitFuel splitLimit name)

/-- The fast SHA-256 of the split route agrees with `Solidity.Hashes.sha256`. -/
def shaAgrees : Bool :=
  [0, 1, 55, 56, 63, 64, 65, 119, 120, 1000].all fun n =>
    let msg := (List.range n).map fun i => (7 * i + n) % 256
    Solidity.GoalPins.Sha256.hashList msg == Solidity.Hashes.sha256 msg

#guard shaAgrees

run_cmd probe ``Solidity.Goals.tacletsPartitioned
run_cmd probeSplit ``Solidity.Goals.tacletsPartitioned
run_cmd probeSplit ``Solidity.Goals.compilerTotal
run_cmd probeSplit ``Solidity.Goals.headlineIsNoPaymentRevert
run_cmd probeSplit ``Solidity.Goals.compilerEndpointCorrect
run_cmd probeSplit ``Solidity.Goals.compilerCorrectCollisionFree

end Solidity.Examples.GoalPins.Probe
