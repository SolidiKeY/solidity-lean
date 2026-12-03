import Solidity.Goals
import Solidity.AuditData.RegenerationSound
import Solidity.Automation.Summary.Sound
import Solidity.Backend.CompilerEndpoint
import Solidity.Backend.CompilerOptimized
import Solidity.Backend.CompilerTotal
import Solidity.Backend.CompilerTotalWide
import Solidity.Backend.CompilerTotalWideStructural
import Solidity.Backend.Payments.Headlines
import Solidity.Calculus.RuleShapes
import Solidity.Controls.OffPath
import Solidity.Correctness.IntrinsicSession.Main
import Solidity.Correctness.IntrinsicSession.Storage
import Solidity.Correctness.Panic.Main
import Solidity.Correctness.Panic.Provenance
import Solidity.Dedup.Preserved
import Solidity.Docs.ProseCalibrated
import Solidity.Docs.ProseRatio
import Solidity.Examples.Goals.YulAcceptedCompilesWithArtifact.AcceptedArtifact
import Solidity.Goals.PanicRun
import Solidity.Goals.PanicSource
import Solidity.Hash.CompilerCorrect.Prefix
import Solidity.LeanInventory.Sound
import Solidity.Syntax.Elab.Lower
import Solidity.Theorems
import Solidity.TrustSurface.Closed
import Solidity.Yul.Checks.Arithmetic
import Solidity.Yul.Layout.Main
import Solidity.Yul.Layout.Pilot

/-! Temporary-environment controls for statement pinning. -/

open Lean Elab Command

-- Both evaluations start from the same environment and use identical declaration names.
run_cmd do
  let evaluate (sources : List String) : CommandElabM (List Nat) :=
    withoutModifyingEnv do
      for source in sources do
        elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command source)
      match Solidity.GoalPins.digest (← getEnv) 96
          `Solidity.Examples.Goals.Pins.Fixture.target with
      | .ok bytes => pure bytes
      | .error err => throwError "fixture digest failed: {Solidity.GoalPins.errorLabel err}"
  let endpoint := fun (premise : String) => [
    "def Solidity.Examples.Goals.Pins.Fixture.EndpointWith (compile : Nat → Option Nat) (refused : Nat → Nat → Nat → Bool) (Input AgreesExact : Nat → Nat → Nat → Nat → Prop) : Prop := ∀ b, compile b = none ∨ ∃ r, compile b = some r ∧ ∀ L frame, (refused r L frame = true ∧ ∀ world, ¬ Input r L frame world) ∨ (" ++ premise ++ "∀ world, Input r L frame world → AgreesExact r L frame world)",
    "@[goal Solidity.Examples.Goals.Pins.Fixture.proof] def Solidity.Examples.Goals.Pins.Fixture.target : Prop := Solidity.Examples.Goals.Pins.Fixture.EndpointWith (fun _ => none) (fun _ _ _ => false) (fun _ _ _ _ => True) (fun _ _ _ _ => True)"]
  let original ← evaluate (endpoint "refused r L frame = false ∧ ")
  let weakened ← evaluate (endpoint "")
  unless original != weakened do
    throwError "endpoint premise removal did not change its pin"
  let data := fun (extra : String) => [
    "inductive Solidity.Examples.Goals.Pins.Fixture.Data where | first | second " ++ extra,
    "@[goal Solidity.Examples.Goals.Pins.Fixture.proof] def Solidity.Examples.Goals.Pins.Fixture.target : Prop := ∀ x : Solidity.Examples.Goals.Pins.Fixture.Data, x = x"]
  let two ← evaluate (data "")
  let three ← evaluate (data "| third")
  unless two == three do
    throwError "data constructor addition changed its folded pin"
  for name in [`Solidity.Examples.Goals.Pins.Fixture.EndpointWith,
      `Solidity.Examples.Goals.Pins.Fixture.Data,
      `Solidity.Examples.Goals.Pins.Fixture.target] do
    if (← getEnv).contains name then
      throwError "pin fixture escaped its temporary environment: {name}"

/-- error: goal pin: digest mismatch for Solidity.Examples.Goals.Pins.Fixture.target -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command
    "@[goal Solidity.Examples.Goals.Pins.Fixture.proof] def Solidity.Examples.Goals.Pins.Fixture.target : Prop := True")
  let .ok bytes := Solidity.GoalPins.digest (← getEnv) 24
      `Solidity.Examples.Goals.Pins.Fixture.target
    | throwError "wrong-byte fixture digest failed"
  unless bytes.length == 32 do throwError "wrong-byte fixture digest is not 32 bytes"
  let wrong := bytes.modify 0 (fun byte => (byte + 1) % 256)
  unless wrong != bytes do throwError "wrong-byte fixture did not change a byte"
  let row := "#goal_pin Solidity.Examples.Goals.Pins.Fixture.target \"H503\" gp_bytes " ++
    String.intercalate " " (wrong.map toString) ++ " end gp_fuel 24"
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command row)
