import Solidity.Correctness.Panic.SessionFrame

/-!
# Bytes and controls for the session-frame counterexamples

An overflow has 36 bytes in the runner and none in the current frame. A failed
assertion and a plain revert are controls: there the projection agrees, and
`IntrinsicSession.Matches` accepts the runner's bytes.
-/

namespace Solidity.Examples.Panic.SessionFrame

open Solidity.Correctness.Panic.SessionFrame
open Solidity.Semantics.Panic
open Solidity.Goals.IntrinsicSession (Matches)

/-- The 36 bytes of `Panic(0x11)`. -/
example : Semantics.encodePanic Code.arithmetic.code =
    [0x4e, 0x48, 0x7b, 0x71] ++ List.replicate 31 0 ++ [0x11] := by decide +kernel

/-- The current frame's data for the same overflow is empty. -/
example : (match (frame overflowBody []).2 with
    | .error halt => some halt.data
    | .ok _ => none) = some [] := rfl

/-- `assert(false);` -/
def assertBody : Prog cell [] [] := .cons (.assert (.simple (.bool false))) .nil

example : (Run.program assertBody (start [])).toV1 = assertBody.run (start []) := rfl

example : (frame assertBody []).2 = .error .panic := rfl

example : Matches (frame assertBody []).2 (.revert (Semantics.encodePanic Code.assert.code)) :=
  ⟨rfl, _, rfl, fun h => absurd rfl h⟩

/-- `revert();` -/
def revertBody : Prog cell [] [] := .cons .revert .nil

example : (Run.program revertBody (start [])).toV1 = revertBody.run (start []) := rfl

example : Matches (frame revertBody []).2 (.revert []) := ⟨rfl, _, rfl, fun _ => rfl⟩

/-! ## Axiom pins -/

/-- info: 'Solidity.Correctness.Panic.SessionFrame.overflow_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms overflow_frame
/-- info: 'Solidity.Correctness.Panic.SessionFrame.overflow_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms overflow_program
/-- info: 'Solidity.Correctness.Panic.SessionFrame.overflow_not_projected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms overflow_not_projected
/-- info: 'Solidity.Correctness.Panic.SessionFrame.overflow_not_matches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms overflow_not_matches
/-- info: 'Solidity.Correctness.Panic.SessionFrame.catch_frame_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms catch_frame_ext
/-- info: 'Solidity.Correctness.Panic.SessionFrame.catch_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms catch_frame
/-- info: 'Solidity.Correctness.Panic.SessionFrame.catch_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms catch_program
/-- info: 'Solidity.Correctness.Panic.SessionFrame.catch_not_projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms catch_not_projected
/-- info: 'Solidity.Correctness.Panic.SessionFrame.catch_not_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms catch_not_matches
/-- info: 'Solidity.Correctness.Panic.SessionFrame.runner_not_refinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms runner_not_refinement
/-- info: 'Solidity.Correctness.Panic.SessionFrame.runner_not_refinement_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms runner_not_refinement_with
/-- info: 'Solidity.Correctness.Panic.SessionFrame.start_enters' depends on axioms: [propext] -/
#guard_msgs in #print axioms start_enters
/-- info: 'Solidity.Correctness.Panic.SessionFrame.overflow_stays' depends on axioms: [propext] -/
#guard_msgs in #print axioms overflow_stays
/-- info: 'Solidity.Correctness.Panic.SessionFrame.catch_stays' depends on axioms: [propext] -/
#guard_msgs in #print axioms catch_stays
/-- info: 'Solidity.Correctness.Panic.SessionFrame.catch_bytes_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms catch_bytes_current
/-- info: 'Solidity.Correctness.Panic.SessionFrame.catch_bytes_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms catch_bytes_program

end Solidity.Examples.Panic.SessionFrame
