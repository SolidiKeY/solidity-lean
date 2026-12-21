import Solidity.Yul.ClosedHorizon
import Solidity.Source.Semantics

/-! Adapt the closed evaluator's horizons to S03's EXISTING firstDone.
This does not embed Yul statements in Source.RStmt or model dirty Solidity locals. -/
namespace Solidity.Yul.Closed

def sourceResult {α : Type} : Option α → Except Solidity.Source.Halt α × Unit
  | none => (.error .timeout, ())
  | some result => (.ok result, ())

theorem sourceResult_done {α : Type} (result : Option α) :
    Solidity.Source.Done (sourceResult result) = result.isSome := by
  cases result <;> rfl

theorem firstDone_none_iff {α : Type} (run : Nat → Option α) :
    (∀ bound, Solidity.Source.firstDone (fun fuel => sourceResult (run fuel)) bound = none) ↔
      ∀ fuel, run fuel = none := by
  rw [Solidity.Source.firstDone_none_iff]
  constructor
  · intro h fuel
    have hd := h fuel
    rw [sourceResult_done] at hd
    cases hr : run fuel with
    | none => rfl
    | some result => rw [hr] at hd; cases hd
  · intro h fuel
    rw [h fuel]
    rfl



end Solidity.Yul.Closed
