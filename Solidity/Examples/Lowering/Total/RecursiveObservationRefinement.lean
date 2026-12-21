import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

namespace Solidity.Examples.Lowering.Total.RecursiveObservationRefinement

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.LoopExhaustionReference
open Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3
open Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3.RecursiveObservation
open Solidity.Source.AssumptionV2

/-- The false assumption is inside a recursively evaluated loop body. -/
def loopItems (E : Source.Env) : Source.AssumptionV2.Items E [] false .body [] [] :=
  .stmt (.whileLoop (.bool true) (.block (.assume ⟨"inside-loop", .bool false⟩ .nil))) .nil

def loopSource (E : Source.Env) : SourceProgram :=
  ⟨E, [], false, .body, [], [], (loopItems E).erase⟩

/-- No field is specialized: plans, calldata, frames and arbitrary placeholders
are retained even though this particular path does not invoke a continuation. -/
def decorate {E : Source.Env} (e : SourceExecution (loopSource E)) :
    Recursive.Decoration (loopSource E) e where
  items := loopItems E
  items_erase := rfl
  program := .legacy e.glob.prog
  placeholder := e.placeholder.map (fun p => Continuation.ofSource p [] [] [])
  placeholder_erase := by cases e.placeholder <;> rfl

theorem recursive_refusal {E : Source.Env} (e : SourceExecution (loopSource E)) :
    Recursive.Exhausted (decorate e) 10 := by
  rcases e with ⟨glob, frame, nps, placeholder, initial, plan, known⟩
  cases known <;> exact ⟨_, rfl⟩

/-- At the same complete input, zero is unresolved and ten actually refuses. -/
theorem unresolved_then_exhausted {E : Source.Env} (e : SourceExecution (loopSource E)) :
    observeResult (Recursive.execute (decorate e) 0) = ⟨[], none⟩ ∧
      (observeResult (Recursive.execute (decorate e) 10)).final = some .exhausted :=
  ⟨timeout_unresolved _ _ rfl, (terminal_exhausted_iff _ _).mpr (recursive_refusal e)⟩

/-- The constructed policy has the same actual refusal observation. -/
theorem policy_refusal {E : Source.Env} (e : SourceExecution (loopSource E)) :
    ((policy (loopSource E) decorate).observe e 10
      (fun n => Recursive.execute (decorate e) n)).final = some .exhausted :=
  (unresolved_then_exhausted e).2

/-- Legacy equality applies to these same arbitrary full executions as well. -/
theorem legacy_same_horizon {E : Source.Env} (e : SourceExecution (loopSource E)) (n : Nat) :
    forget (observeResult (Recursive.execute (Recursive.Decoration.legacy _ e) n)) =
      (Observe.source (loopSource E)).observe e n e.result := legacy_projection _ e n

end Solidity.Examples.Lowering.Total.RecursiveObservationRefinement
