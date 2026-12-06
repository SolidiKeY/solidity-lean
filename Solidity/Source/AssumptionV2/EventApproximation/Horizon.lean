import Solidity.Source.AssumptionV2.EventApproximation.Callbacks

/-! Conditional composition across horizons. The branch owners must establish
both hypotheses for the actual successor; these helpers do not establish
production coverage, the cross-model bridge, or lowerLoopsCorrect. -/
namespace Solidity.Source.AssumptionV2

variable {E : Env} {Γ : RCtx} {α : Type}

namespace EventApprox
/-- Composition retains the timeout alternative and equality of the complete run. -/
theorem trans {first middle later : AM E Γ α}
    (left : EventApprox first middle) (right : EventApprox middle later) :
    EventApprox first later := by
  refine ⟨left.growsFirst, right.growsLater, fun before => ?_⟩
  rcases left.step before with ⟨timeout, tracePrefix⟩ | same
  · exact .inl ⟨timeout, tracePrefix.trans (right.events before)⟩
  · rcases right.step before with ⟨timeout, tracePrefix⟩ | same'
    · exact .inl ⟨by rw [same]; exact timeout, by rw [same]; exact tracePrefix⟩
    · exact .inr (same.trans same')

/-- Every finite result, including refusal, keeps results, locals and state. -/
theorem run_eq_of_not_timeout {first later : AM E Γ α}
    (h : EventApprox first later) (before : State E Γ)
    (finite : (first.run before).1 ≠ .error (.source .timeout)) :
    first.run before = later.run before := by
  rcases h.step before with ⟨timeout, _⟩ | same
  · exact False.elim (finite timeout)
  · exact same
end EventApprox

namespace FamilyEventApprox
/-- Reflexivity requires growth of every callback at its actual typed state. -/
theorem refl {ops : Family E} (grows : FamilyEventGrow ops) :
    FamilyEventApprox ops ops := fun invocation => EventApprox.refl (grows invocation)

/-- Pointwise composition keeps every dependent callback argument intact. -/
theorem trans {first middle later : Family E}
    (left : FamilyEventApprox first middle) (right : FamilyEventApprox middle later) :
    FamilyEventApprox first later := fun invocation => (left invocation).trans (right invocation)
end FamilyEventApprox

/-- Obligations owned by production successor proofs, explicitly at successive
horizons. Neither field is discharged by the induction helper. -/
structure HorizonEventHypotheses (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : Prop where
  firstSuccessorGrowth : FamilyEventGrow (Family.successor G program plan 0 Family.zero)
  successorPreserves : ∀ n,
    FamilyEventApprox (family G program plan n) (family G program plan (n + 1)) →
    FamilyEventApprox
      (Family.successor G program plan n (family G program plan n))
      (Family.successor G program plan (n + 1) (family G program plan (n + 1)))

namespace HorizonEventHypotheses
variable {G : Glob E} {program : Program G.prog} {plan : FailureExecution.RuntimePlan}

/-- Adjacent comparisons follow by induction using the actual successor. -/
theorem adjacent (h : HorizonEventHypotheses G program plan) (n : Nat) :
    FamilyEventApprox (family G program plan n) (family G program plan (n + 1)) := by
  induction n with
  | zero => exact FamilyEventApprox.zero_to_first G program plan h.firstSuccessorGrowth
  | succ n ih => exact h.successorPreserves n ih

/-- Growth at every horizon is obtained from its adjacent comparison. -/
theorem grows (h : HorizonEventHypotheses G program plan) (n : Nat) :
    FamilyEventGrow (family G program plan n) := FamilyEventApprox.growsFirst (h.adjacent n)

/-- Arbitrarily separated ordered horizons retain the complete approximation. -/
theorem ordered (h : HorizonEventHypotheses G program plan) {n m : Nat} (order : n ≤ m) :
    FamilyEventApprox (family G program plan n) (family G program plan m) := by
  induction m with
  | zero =>
    have same : n = 0 := Nat.eq_zero_of_le_zero order
    subst n
    exact @FamilyEventApprox.refl E (family G program plan 0) (@grows E G program plan h 0)
  | succ m ih =>
    by_cases same : n = m + 1
    · subst n
      exact FamilyEventApprox.refl (grows h (m + 1))
    · have earlier : n ≤ m := by omega
      exact FamilyEventApprox.trans (ih earlier) (h.adjacent m)

/-- Export through inFamily_actual for every actual Traversal invocation. -/
theorem invocation (h : HorizonEventHypotheses G program plan) {n m : Nat} (order : n ≤ m)
    (call : Traversal.Invocation E Γ α) :
    EventApprox (call.run G program plan n) (call.run G program plan m) :=
  FamilyEventApprox.run G program plan (h.ordered order) call

/-- Event order remains a prefix even when the earlier run times out. -/
theorem events (h : HorizonEventHypotheses G program plan) {n m : Nat} (order : n ≤ m)
    (call : Traversal.Invocation E Γ α) (before : State E Γ) :
    ((call.run G program plan n).run before).2.2.events <+:
      ((call.run G program plan m).run before).2.2.events :=
  (h.invocation order call).events before

/-- A non-timeout earlier result fixes the entire action run, including refusal. -/
theorem run_eq_of_not_timeout (h : HorizonEventHypotheses G program plan)
    {n m : Nat} (order : n ≤ m) (call : Traversal.Invocation E Γ α) (before : State E Γ)
    (finite : ((call.run G program plan n).run before).1 ≠ .error (.source .timeout)) :
    (call.run G program plan n).run before = (call.run G program plan m).run before :=
  (h.invocation order call).run_eq_of_not_timeout before finite
end HorizonEventHypotheses
end Solidity.Source.AssumptionV2
