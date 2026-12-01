import Solidity.Source.AssumptionV2.Execution
import Solidity.Source.FailureEvaluatorStability

/-! Compositional stability obligations for the refusal-aware operations.
These lemmas do not assert stability of a recursive Source interpreter: that
interpreter must establish this relation for its actual execution families. -/
namespace Solidity.Source.AssumptionV2

variable {E : Env} {Γ : RCtx} {α : Type}

/-- All-input horizon approximation. Only finite timeout can gain information;
completion, ordinary failure and refusal must keep the entire result and state. -/
def Below (left right : AM E Γ α) : Prop :=
  ∀ state, (left.run state).1 = .error (.source .timeout) ∨ left.run state = right.run state

theorem Below.refl (action : AM E Γ α) : Below action action := fun _ => .inr rfl

theorem Below.trans {first middle last : AM E Γ α}
    (left : Below first middle) (right : Below middle last) : Below first last :=
  fun state => (left state).elim Or.inl (fun eq =>
    (right state).elim (fun timeout => .inl ((congrArg Prod.fst eq).trans timeout))
      (fun eq' => .inr (eq.trans eq')))

theorem Below.mono {family : Nat → AM E Γ α}
    (step : ∀ n, Below (family n) (family (n + 1))) {n m : Nat} (more : n ≤ m) :
    Below (family n) (family m) :=
  Nat.le.rec (Below.refl _) (fun {k} _ ih => Below.trans ih (step k)) more

/-- The existing Source relation is reused only for lifted unchanged operations. -/
theorem Below.lift {first later : Solidity.Source.EM E Γ α}
    (relation : Solidity.Source.Below first later) : Below (AM.lift first) (AM.lift later) := by
  intro state
  rw [AM.lift_run, AM.lift_run]
  rcases relation state with ht | he
  · left
    simp only [AM.inject, ht]
  · exact .inr (congrArg AM.inject he)

/-- An assumption check preserves the all-input relation, including nested refusals. -/
theorem Below.check {first later : RExpr E Γ .bool → AM E Γ Bool} (point : Point E Γ)
    (relation : Below (first point.site.guard.expression) (later point.site.guard.expression)) :
    Below (AM.check first point) (AM.check later point) := by
  intro state
  rcases relation state with ht | he
  · rcases h : (first point.site.guard.expression).run state with ⟨result, after⟩
    rw [h] at ht
    cases ht
    exact .inl (congrArg Prod.fst (AM.check_error first point state after (.source .timeout) h))
  · right
    simp only [AM.check, ExceptT.run, ExceptT.mk] at *
    rw [he]

/-- Primitive horizon control using the actual legacy evaluator, not a recursive
annotation interpreter. Calls inside this evaluator remain legacy calls. -/
example (point : Point E Γ)
    {n m : Nat} (more : n ≤ m) :
    let evaluate := fun fuel e => AM.lift (do
      let .bool value ← getV (← evalE point.global point.frame fuel e point.plan point.calldataKnown)
      pure value)
    Below (AM.check (evaluate n) point) (AM.check (evaluate m) point) := by
  apply Below.mono (fun k => ?_) more
  apply Below.check
  apply Below.lift
  refine Solidity.Source.Below.bind ?_ (fun _ => Solidity.Source.Below.refl _)
  cases h : point.plan with
  | none => exact (belowAtKnown point.global k).evalE point.calldataKnown point.frame _
  | some points =>
    exact (FailureExecution.PlannedBelow.belowAtKnown point.global points k).evalE point.calldataKnown point.frame _

end Solidity.Source.AssumptionV2
