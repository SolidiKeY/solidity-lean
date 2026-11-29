import Solidity.Correctness.Lowering.Total.Pipeline.Allocation

/-! Logical state-transition checks, not successful-pipeline coverage. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation

/-- A reused callee starts below the caller counter and retains its memo. -/
example (sc : ElabScope) (locals : ECtx) :
    let memo : CallMemo := { starts := [(calleeKey "f" false sc, 3)] }
    (((CallMemo.enter true "f" false).run sc).run (locals, 10)).run memo =
      .ok (((some 3, 10), (locals, 3)), memo) := by
  dsimp only
  rw [enter_run]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Semantics.lookupBy]

/-- Returning from a reused body cannot lower the caller's high-water mark. -/
example (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    (((CallMemo.leave (some 3, 10)).run sc).run (locals, 5)).run memo =
      .ok (((), (locals, 10)), memo) := leave_run _ _ _ _ _

/-- A body that exceeds that mark keeps its newly advanced counter. -/
example (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    (((CallMemo.leave (some 3, 10)).run sc).run (locals, 12)).run memo =
      .ok (((), (locals, 12)), memo) := leave_run _ _ _ _ _

/-- A first shared call records its start without rewinding. -/
example (sc : ElabScope) (locals : ECtx) :
    (((CallMemo.enter true "f" false).run sc).run (locals, 10)).run {} =
      .ok (((none, 10), (locals, 10)),
        { starts := [(calleeKey "f" false sc, 10)] }) := rfl

/-- An unshared call leaves even an existing memo unchanged. -/
example (sc : ElabScope) (locals : ECtx) (memo : CallMemo) :
    (((CallMemo.enter false "f" false).run sc).run (locals, 10)).run memo =
      .ok (((none, 10), (locals, 10)), memo) := rfl

end Solidity.Examples.Lowering.Total.Pipeline.Allocation
