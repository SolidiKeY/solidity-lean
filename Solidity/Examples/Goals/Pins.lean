import Solidity.Goals
import Solidity.Backend.CompilerEndpoint
import Solidity.Backend.CompilerOptimized
import Solidity.Hash.CompilerCorrect.Prefix
import Solidity.Backend.Payments.Headlines
import Solidity.Theorems
import Solidity.Syntax.Elab.Lower
import Solidity.Yul.Checks.Arithmetic
import Solidity.Correctness.Panic.Main
import Solidity.Correctness.Panic.Provenance
import Solidity.Goals.PanicRun
import Solidity.Goals.PanicSource
import Solidity.Docs.ProseCalibrated
import Solidity.Docs.ProseRatio
import Solidity.Calculus.RuleShapes
import Solidity.Backend.CompilerTotal
import Solidity.Yul.Layout.Pilot
import Solidity.Yul.Layout.Main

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
  if (← getEnv).contains `Solidity.Examples.Goals.Pins.Fixture.target then
    throwError "pin fixture escaped its temporary environment"

/-- error: goal pin: digest mismatch for Solidity.Examples.Goals.Pins.Fixture.target -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command
    "@[goal Solidity.Examples.Goals.Pins.Fixture.proof] def Solidity.Examples.Goals.Pins.Fixture.target : Prop := True")
  let .ok bytes := Solidity.GoalPins.digest (← getEnv) 24
      `Solidity.Examples.Goals.Pins.Fixture.target
    | throwError "wrong-byte fixture digest failed"
  let wrong := bytes.modify 0 (fun byte => (byte + 1) % 256)
  let row := "#goal_pin Solidity.Examples.Goals.Pins.Fixture.target \"H503\" gp_bytes " ++
    String.intercalate " " (wrong.map toString) ++ " end gp_fuel 24"
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command row)
