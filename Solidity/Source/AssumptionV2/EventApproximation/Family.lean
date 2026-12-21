import Solidity.Source.AssumptionV2.EventApproximation.Control
import Solidity.Source.AssumptionV2.EventApproximation.Expressions
import Solidity.Source.AssumptionV2.EventApproximation.Horizon
import Solidity.Source.AssumptionV2.EventApproximation.Runtime

/-! Comparison of the closed Source event family at every ordered pair of
horizons. Actual invocation equations, refusal, and complete earlier outcomes
are kept throughout. -/
namespace Solidity.Source.AssumptionV2
namespace ClosedEventHorizon

variable {E : Env}

private theorem actualSuccessor (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) {first later : Family E}
    (ih : FamilyEventApprox first later) :
    FamilyEventApprox (Family.successor G program plan n first)
      (Family.successor G program plan (n + 1) later) := by
  have controls := EventControl.successor ih G program plan n
  intro Γ α invocation
  cases invocation with
  | expression F known path calls e =>
    exact EventExpressions.expression ih G program plan n F known path calls e
  | pair F known path calls a b =>
    exact EventExpressions.pair ih G program plan n F known path calls a b
  | args F known path calls es =>
    exact EventExpressions.args ih G program plan n F known path calls es
  | converted F known path calls es =>
    exact EventExpressions.converted ih G program plan n F known path calls es
  | reversed F known path calls es =>
    exact EventExpressions.reversed ih G program plan n F known path calls es
  | location F known path calls l =>
    exact EventExpressions.location ih G program plan n F known path calls l
  | builtin F known path calls b es τ =>
    exact EventExpressions.builtin ih G program plan n F known path calls b es τ
  | pay F known path calls a value =>
    exact EventExpressions.pay ih G program plan n F known path calls a value
  | statement F known path calls nps ph s locals =>
    exact controls.statement F known path calls nps ph s locals
  | items F known path calls nps ph s locals =>
    exact controls.items F known path calls nps ph s locals
  | loop F known path calls nps ph cond post body locals =>
    exact controls.loop F known path calls nps ph cond post body locals
  | modifiers F known body decorated mods locals bodyPath modsPath calls =>
    exact controls.modifiers F known body decorated mods locals bodyPath modsPath calls
  | internal F known path calls d values rs =>
    exact RuntimeEvent.internal G program plan n ih F known path calls d values rs
  | library F path calls d values rs =>
    exact RuntimeEvent.library G program plan n ih F path calls d values rs
  | address F path calls a value input static =>
    exact RuntimeEvent.address G program plan n ih F path calls a value input static
  | entry path calls a sender value input static c depth saved =>
    exact RuntimeEvent.entry G program plan n ih path calls a sender value input static c depth saved
  | environment path calls depth static =>
    exact RuntimeEvent.environment G program plan n ih path calls depth static
  | dispatch F path calls input =>
    exact RuntimeEvent.dispatch G program plan n ih F path calls input

private theorem zeroGrowth : FamilyEventGrow (Family.zero : Family E) := by
  intro Γ α invocation before
  cases invocation <;> exact List.prefix_refl _

private theorem actualHypotheses (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : HorizonEventHypotheses G program plan := by
  have zeroPair : FamilyEventApprox (Family.zero : Family E) Family.zero :=
    FamilyEventApprox.zero zeroGrowth
  have firstStep : FamilyEventApprox (Family.successor G program plan 0 Family.zero)
      (Family.successor G program plan 1 Family.zero) :=
    @actualSuccessor E G program plan 0 Family.zero Family.zero zeroPair
  refine ⟨@FamilyEventApprox.growsFirst E _ _ firstStep, ?_⟩
  intro n ih Γ α invocation
  exact @actualSuccessor E G program plan n (family G program plan n)
    (family G program plan (n + 1)) ih Γ α invocation

/-- The actual closed family grows from each horizon to its immediate successor. -/
theorem actualAdjacent (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) :
    FamilyEventApprox (family G program plan n) (family G program plan (n + 1)) := by
  intro Γ α invocation
  exact @HorizonEventHypotheses.adjacent E G program plan (actualHypotheses G program plan)
    n Γ α invocation

/-- The actual closed families compare at any ordered horizons. -/
theorem actualOrdered (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) {n m : Nat} (order : n ≤ m) :
    FamilyEventApprox (family G program plan n) (family G program plan m) := by
  intro Γ α invocation
  exact @HorizonEventHypotheses.ordered E G program plan (actualHypotheses G program plan)
    n m order Γ α invocation

/-- Every actual invocation retains its ordered event prefix on timeout and
its entire run on any finite earlier outcome, including refusal. -/
theorem actualInvocation (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) {n m : Nat} (order : n ≤ m)
    {Γ : RCtx} {α : Type} (invocation : Traversal.Invocation E Γ α) :
    EventApprox (invocation.run G program plan n) (invocation.run G program plan m) :=
  FamilyEventApprox.run G program plan (actualOrdered G program plan order) invocation

/-- Actual events retain their order as a prefix of the later observation. -/
theorem actualEventPrefix (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) {n m : Nat} (order : n ≤ m)
    {Γ : RCtx} {α : Type} (invocation : Traversal.Invocation E Γ α) (before : State E Γ) :
    ((invocation.run G program plan n).run before).2.2.events <+:
      ((invocation.run G program plan m).run before).2.2.events :=
  (actualInvocation G program plan order invocation).events before

/-- A non-timeout earlier run fixes the entire result, including a refusal. -/
theorem actualRunEq (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) {n m : Nat} (order : n ≤ m)
    {Γ : RCtx} {α : Type} (invocation : Traversal.Invocation E Γ α) (before : State E Γ)
    (finite : ((invocation.run G program plan n).run before).1 ≠ .error (.source .timeout)) :
    (invocation.run G program plan n).run before = (invocation.run G program plan m).run before :=
  (actualInvocation G program plan order invocation).run_eq_of_not_timeout before finite

end ClosedEventHorizon
end Solidity.Source.AssumptionV2
