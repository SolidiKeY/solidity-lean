import Solidity.Tools.GoalPins
import Solidity.Tools.GoalPins.Laws

/-! # Laws of the goal-pin operations, field by field

Each `GoalPinSpecV2.Laws` field for `Solidity.GoalPins.operations` except `check_exact`.
As stated, `check_exact` reads `(ObservedSnapshot s → check … = out) ↔ CheckGraph … out`
(`→` binds tighter than `↔`), and `GoalPinsUnsat.goalPinsCorrect_false` refutes it. Here
`operations_check_exact_observed` proves the observed-snapshot form `ObservedSnapshot s → (… ↔ …)`.
`laws_of_check_exact` shows that the stated field is the only missing hypothesis. Nothing here
claims `Solidity.Goals.goalPinsCorrect`. -/

open Solidity.Goals Solidity.Goals.GoalPinSpec Solidity.Goals.GoalPinSpecV2

namespace Solidity.GoalPins

theorem operations_decode_exact (rows : List RawPin) (output : Except Error (List Pin)) :
    operations.decode rows = output ↔ DecodeGraph rows output :=
  Decode.decode_exact rows output

theorem operations_raw_current_route (fuel : Nat) (manifest : Manifest) (rows : List RawPin) :
    operations.rawCurrent fuel manifest rows = (do
      match operations.decode rows with
      | .error err => pure (.error err)
      | .ok pins => operations.current fuel manifest pins) := rfl

theorem operations_recompute_exact (env : Lean.Environment) (fuel : Nat) (name : Lean.Name)
    (output : Except Error Tree) :
    operations.recompute env fuel name = output ↔ RootGraph env fuel name output :=
  recompute_exact env fuel name output

/-- `check_exact` with the hypothesis bracketed as `ObservedSnapshot s → (… ↔ …)`.
This is not the stated field. -/
theorem operations_check_exact_observed (snapshot : Snapshot) (fuel : Nat) (manifest : Manifest)
    (pins : List Pin) (output : Except Error Unit) (_ : ObservedSnapshot snapshot) :
    (operations.check snapshot fuel manifest pins = output ↔
      CheckGraph snapshot manifest pins fuel output) :=
  Check.check_exact snapshot fuel manifest pins output

theorem operations_current_route (fuel : Nat) (manifest : Manifest) (pins : List Pin) :
    operations.current fuel manifest pins = (do
      let snapshot ← readSnapshot
      match snapshot with
      | .error err => pure (.error err)
      | .ok s => pure (operations.check s fuel manifest pins)) := rfl

theorem operations_graph_deterministic (env : Lean.Environment) (fuel : Nat) (name : Lean.Name)
    (a b : Except Error Tree) :
    RootGraph env fuel name a → RootGraph env fuel name b → a = b :=
  graph_deterministic env fuel name a b

theorem operations_check_deterministic (s : Snapshot) (m : Manifest) (pins : List Pin)
    (fuel : Nat) (a b : Except Error Unit) :
    CheckGraph s m pins fuel a → CheckGraph s m pins fuel b → a = b :=
  Check.check_graph_deterministic s m pins fuel a b

theorem operations_budget_adequate (env : Lean.Environment) (name : Lean.Name) (fuel : Nat)
    (tree : Tree) (h : RootGraph env fuel name (.ok tree)) (larger : Nat) (hle : fuel ≤ larger) :
    RootGraph env larger name (.ok tree) :=
  graph_budget_adequate env name fuel tree h larger hle

theorem operations_supported_complete (env : Lean.Environment) (name : Lean.Name)
    (h : Supported env name) :
    ∃ bound tree, ∀ fuel, bound ≤ fuel → operations.recompute env fuel name = .ok tree :=
  supported_complete env name h

theorem operations_correct_pins_complete (s : Snapshot) (m : Manifest) (pins : List Pin)
    (_ : ObservedSnapshot s) (correct : CorrectPins s m pins) :
    ∃ bound, ∀ fuel, bound ≤ fuel → operations.check s fuel m pins = .ok () :=
  Check.correct_pins_complete s m pins correct

theorem operations_success_encodes (env : Lean.Environment) (fuel : Nat) (name : Lean.Name)
    (tree : Tree) (graph : RootGraph env fuel name (.ok tree)) :
    ∃ bytes, EncodingV2.encode tree = some bytes :=
  Encode.success_encodes env fuel name tree graph

theorem operations_collision_boundary (a b : Tree) (bytesA bytesB : List Nat)
    (_ : EncodingV2.encode a = some bytesA) (_ : EncodingV2.encode b = some bytesB)
    (h : CollisionFreeOn bytesA bytesB)
    (digestEq : Solidity.Hashes.sha256 bytesA = Solidity.Hashes.sha256 bytesB) :
    bytesA = bytesB :=
  collision_boundary bytesA bytesB h digestEq

/-- Every field but the stated `check_exact` holds for `operations`. That field is the only
hypothesis, and `GoalPinsUnsat.goalPinsCorrect_false` shows that it cannot be discharged. -/
theorem laws_of_check_exact
    (h : ∀ snapshot fuel manifest pins output, ObservedSnapshot snapshot →
      operations.check snapshot fuel manifest pins = output ↔
        CheckGraph snapshot manifest pins fuel output) :
    Laws operations where
  decode_exact := operations_decode_exact
  raw_current_route := operations_raw_current_route
  recompute_exact := operations_recompute_exact
  check_exact := h
  current_route := operations_current_route
  graph_deterministic := operations_graph_deterministic
  check_deterministic := operations_check_deterministic
  budget_adequate := operations_budget_adequate
  supported_complete := operations_supported_complete
  correct_pins_complete := operations_correct_pins_complete
  success_encodes := operations_success_encodes
  collision_boundary := operations_collision_boundary

end Solidity.GoalPins
