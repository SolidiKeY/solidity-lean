import Solidity.Correctness.Lowering.Total.ExecutionObservation

namespace Solidity.Examples.Lowering.Total.ExecutionObservation

open Solidity.Source

/-- Empty Source code exhausts horizon zero without modifying its state. -/
theorem empty_timeout {E R M k Γ} (G : Glob E) (F : Fr) (nps : Nat)
    (ph : Option (Ph E)) (ls : Locals E.layout Γ) (st : Locals E.layout [] × St E)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (Source.ExecutionObservation.execute G F 0 nps ph
      (RItems.nil : RItems E R M k Γ Γ) ls st plan known).result =
      (.error .timeout, st) := rfl

/-- The same empty Source code succeeds at horizon one, with all locals and state. -/
theorem empty_success {E R M k Γ} (G : Glob E) (F : Fr) (nps : Nat)
    (ph : Option (Ph E)) (ls : Locals E.layout Γ) (st : Locals E.layout [] × St E)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (Source.ExecutionObservation.execute G F 1 nps ph
      (RItems.nil : RItems E R M k Γ Γ) ls st plan known).result =
      (.ok (.normal ls), st) := rfl

/-- Revert payloads remain distinguishable in failure observations. -/
theorem revert_data {E Γ Δ} (st : Locals E.layout [] × St E) (a b : Roadmap.Bytes) :
    Source.ExecutionObservation.observe (E := E) (Γ := Γ) (Δ := Δ) (.error (.revert a), st) =
      Source.ExecutionObservation.observe (.error (.revert b), st) ↔ a = b := by
  simp only [Source.ExecutionObservation.observe_injective, Prod.mk.injEq,
    Except.error.injEq, Halt.revert.injEq, and_true]

/-- The actual intrinsic assumeFalse instruction exhausts; it does not diverge. -/
theorem assumeFalse_exhausted {C Γ} (s : State C Γ) :
    (Stmt.assumeFalse : Stmt C Γ Γ).run s = .error .exhausted := rfl

/-- Actual revert execution is retained as a failure, not success or divergence. -/
theorem observed_revert {C Γ} (s : State C Γ) :
    (Solidity.ExecutionObservation.execute
      (.cons .revert .nil : Prog C Γ Γ) s).result = .error .revert := rfl

/-- Actual exhaustion survives observation, with no divergence identification. -/
theorem observed_exhaustion {C Γ} (s : State C Γ) :
    Solidity.ExecutionObservation.Exhausted
      (Solidity.ExecutionObservation.execute (.cons .assumeFalse .nil : Prog C Γ Γ) s) ∧
    ¬ Solidity.ExecutionObservation.Diverges
      (Solidity.ExecutionObservation.execute (.cons .assumeFalse .nil : Prog C Γ Γ) s) :=
  ⟨rfl, Solidity.ExecutionObservation.exhausted_not_diverges rfl⟩

end Solidity.Examples.Lowering.Total.ExecutionObservation
