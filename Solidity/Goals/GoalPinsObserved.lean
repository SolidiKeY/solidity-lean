import Solidity.Goals.GoalPinsSpec

/-! The observed-snapshot variant of the goal-pin laws. -/

open Lean Solidity.Goals.GoalPinSpec Solidity.Goals.GoalPinSpecV2

namespace Solidity.Goals.GoalPinSpecV2

structure ObservedLaws (ops : Operations) : Prop where
  decode_exact : ∀ rows output, ops.decode rows = output ↔ DecodeGraph rows output
  raw_current_route : ∀ fuel manifest rows, ops.rawCurrent fuel manifest rows = (do
    match ops.decode rows with
    | .error err => pure (.error err)
    | .ok pins => ops.current fuel manifest pins)
  recompute_exact : ∀ env fuel name output,
    ops.recompute env fuel name = output ↔ RootGraph env fuel name output
  check_exact : ∀ snapshot fuel manifest pins output, ObservedSnapshot snapshot →
    (ops.check snapshot fuel manifest pins = output ↔ CheckGraph snapshot manifest pins fuel output)
  current_route : ∀ fuel manifest pins, ops.current fuel manifest pins = (do
    let snapshot ← readSnapshot
    match snapshot with
    | .error err => pure (.error err)
    | .ok s => pure (ops.check s fuel manifest pins))
  graph_deterministic : ∀ env fuel name a b,
    RootGraph env fuel name a → RootGraph env fuel name b → a = b
  check_deterministic : ∀ s m pins fuel a b,
    CheckGraph s m pins fuel a → CheckGraph s m pins fuel b → a = b
  budget_adequate : ∀ env name fuel tree,
    RootGraph env fuel name (.ok tree) → ∀ larger, fuel ≤ larger →
      RootGraph env larger name (.ok tree)
  supported_complete : ∀ env name, Supported env name →
    ∃ bound tree, ∀ fuel, bound ≤ fuel → ops.recompute env fuel name = .ok tree
  correct_pins_complete : ∀ s m pins, ObservedSnapshot s → CorrectPins s m pins →
    ∃ bound, ∀ fuel, bound ≤ fuel → ops.check s fuel m pins = .ok ()
  success_encodes : ∀ env fuel name tree,
    RootGraph env fuel name (.ok tree) → ∃ bytes, EncodingV2.encode tree = some bytes
  collision_boundary : ∀ a b bytesA bytesB,
    EncodingV2.encode a = some bytesA → EncodingV2.encode b = some bytesB →
    CollisionFreeOn bytesA bytesB →
    Solidity.Hashes.sha256 bytesA = Solidity.Hashes.sha256 bytesB → bytesA = bytesB

end Solidity.Goals.GoalPinSpecV2

namespace Solidity.Goals

open Solidity.Goal

/-- Goal-pin operations satisfy the laws on observed snapshots. -/
@[goal Solidity.GoalPins.observed_correct "gp-observed-snapshot-laws"]
def goalPinsCorrectObserved : Prop :=
  ∃ ops : GoalPinSpecV2.Operations, GoalPinSpecV2.ObservedLaws ops

end Solidity.Goals
