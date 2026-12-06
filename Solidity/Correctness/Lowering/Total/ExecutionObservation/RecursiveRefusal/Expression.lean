import Solidity.Source.AssumptionV2.ExpressionTraversal

/-! Forward expression propagation uses the evaluator's selected callbacks and
successful prefixes. The unchanged receipt retains its typed snapshots and events. -/
namespace Solidity.Source.AssumptionV2.Traversal
namespace ExpressionRefusal

private theorem bind_first {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run before).1 = .error (.refused receipt)) :
    ((action >>= next).run before).1 = .error (.refused receipt) := by
  rw [AM.run_bind]
  rcases step : action.run before with ⟨result, after⟩
  rw [step] at refused
  change result = _ at refused
  cases refused
  rfl

private theorem bind_next {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (before after : State E Γ) (value : α) (receipt : Refusal E)
    (prior : action.run before = (.ok value, after))
    (refused : ((next value).run after).1 = .error (.refused receipt)) :
    ((action >>= next).run before).1 = .error (.refused receipt) := by
  rw [AM.run_bind, prior]
  exact refused

private theorem sub_refusal {E Γ Δ α} (locals : Locals E.layout Δ) (action : AM E Δ α)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run (locals, before.2)).1 = .error (.refused receipt)) :
    ((AM.sub locals action).run before).1 = .error (.refused receipt) := by
  rcases before with ⟨outer, state⟩
  rcases step : action.run (locals, state) with ⟨result, next, after⟩
  simp only [AM.sub, ExceptT.run, ExceptT.mk] at step refused ⊢
  rw [step] at refused ⊢
  change result = _ at refused
  cases refused
  rfl

private theorem admitted_action {E Γ α} (known : Bool) (ty : STy) (action : AM E Γ α)
    (admitted : known = true ∨ ty.containsCalldata = false) :
    AM.withLibraryCalldata known ty action = action := by
  rcases admitted with h | h
  · subst known; rfl
  · cases known <;> simp only [AM.withLibraryCalldata, h, Bool.false_eq_true, ↓reduceIte]

/-- Every sole callback preserves its refusal before the ordinary expression tail. -/
theorem sole {E Γ τ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls)
    (e : RExpr E Γ τ) (invocation : Invocation E Γ α) (before : State E Γ)
    (site : SoleExpression F known path calls e invocation)
    (admitted : known = true ∨ τ.containsCalldata = false) (receipt : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt) :
    (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt := by
  cases site
  all_goals
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    first | exact refused | exact bind_first _ _ _ _ refused

/-- RHS refusal precedes the location callback in all assignment forms. -/
theorem assignment_rhs {E Γ τ σ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls)
    (e : RExpr E Γ τ) (rhs : RExpr E Γ σ) (l : RLVal E Γ τ)
    (site : AssignmentExpression e rhs l) (before : State E Γ)
    (admitted : known = true ∨ τ.containsCalldata = false) (receipt : Refusal E)
    (refused : (Config.of n (.expression F known (path ++ [1]) calls rhs) before).Refused G program plan receipt) :
    (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt := by
  cases site
  all_goals
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    exact bind_first _ _ _ _ refused

/-- A successful RHS supplies exactly the state used by the location callback. -/
theorem assignment_location {E Γ τ σ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls)
    (e : RExpr E Γ τ) (rhs : RExpr E Γ σ) (l : RLVal E Γ τ)
    (site : AssignmentExpression e rhs l) (before after : State E Γ) (value : RVal E.layout σ)
    (admitted : known = true ∨ τ.containsCalldata = false)
    (prior : ((family G program plan n).expression F known (path ++ [1]) calls rhs).run before = (.ok value, after))
    (receipt : Refusal E)
    (refused : (Config.of n (.location F known (path ++ [0]) calls l) after).Refused G program plan receipt) :
    (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt := by
  cases site
  all_goals
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    apply bind_next _ _ _ _ _ _ prior
    exact bind_first _ _ _ _ refused

/-- Each index form evaluates its base before its index or normalization tail. -/
theorem index_base {E Γ τ σ ρ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls)
    (e : RExpr E Γ τ) (a : RExpr E Γ σ) (i : RExpr E Γ ρ)
    (site : IndexExpression e a i) (before : State E Γ)
    (admitted : known = true ∨ τ.containsCalldata = false) (receipt : Refusal E)
    (refused : (Config.of n (.expression F known (path ++ [0]) calls a) before).Refused G program plan receipt) :
    (Config.of (n+1) (.expression F known path calls e) before).Refused G program plan receipt := by
  cases site
  all_goals
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    exact bind_first _ _ _ _ refused

/-- Every existing expression edge propagates the identical child receipt.
No root refusal or syntactic reachability assumption is used. -/
theorem propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : ExpressionEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  cases selected with
  | sole n F known path calls e invocation before site admitted =>
    exact sole G program plan n F known path calls e invocation before site admitted receipt refused
  | assignmentRhs n F known path calls e rhs l site before admitted =>
    exact assignment_rhs G program plan n F known path calls e rhs l site before admitted receipt refused
  | assignmentLocation n F known path calls e rhs l site before after value admitted prior =>
    exact assignment_location G program plan n F known path calls e rhs l site before after value admitted prior receipt refused
  | binaryPair n F known path calls op a b before admitted logical =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls,
      admitted_action _ _ _ admitted, logical, Bool.false_eq_true, ↓reduceIte]
    exact bind_first _ _ _ _ refused
  | binaryLeft n F known path calls op a b before admitted logical =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted, logical, ↓reduceIte]
    exact bind_first _ _ _ _ refused
  | binaryRight n F known path calls op a b before after x k admitted logical prior key chosen =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted, logical, ↓reduceIte]
    rw [← bind_assoc]
    apply bind_next _ _ _ _ _ _ prior
    simp only [key, chosen, Bool.false_eq_true, ↓reduceIte]
    exact bind_first _ _ _ _ refused
  | constantInitializer n F known path calls d typed ri before admitted constant found =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted, constant, found, ↓reduceIte]
    apply bind_first
    exact sub_refusal _ _ _ _ refused
  | indexBase n F known path calls e a i site before admitted =>
    exact index_base G program plan n F known path calls e a i site before admitted receipt refused
  | indexArray n F known path calls a i h before middle after value av admitted prior normal =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    apply bind_next _ _ _ _ _ _ prior
    apply bind_next _ _ _ _ _ _ normal
    exact bind_first _ _ _ _ refused
  | indexBytes n F known path calls a i h before after value admitted prior =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    apply bind_next _ _ _ _ _ _ prior
    exact bind_first _ _ _ _ refused
  | indexMapping n F known path calls a i before middle after value hp p admitted prior normal =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    apply bind_next _ _ _ _ _ _ prior
    apply bind_next _ _ _ _ _ _ normal
    exact bind_first _ _ _ _ refused
  | sliceBase n F known path calls a ha s hs e he last before admitted =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    exact bind_first _ _ _ _ refused
  | sliceStart n F known path calls a ha s hs e he last before after av admitted prior =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    rw [← bind_assoc]
    apply bind_next _ _ _ _ _ _ prior
    exact bind_first _ _ _ _ refused
  | sliceStop n F known path calls a ha s hs e he last before middle after av si admitted base start =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    rw [← bind_assoc]
    apply bind_next _ _ _ _ _ _ base
    rw [← bind_assoc]
    apply bind_next _ _ _ _ _ _ start
    exact bind_first _ _ _ _ refused
  | externalTarget n F known path calls input before admitted =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExternalInput.expression, ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    exact bind_first _ _ _ _ refused
  | externalValue n F known path calls input before after address admitted prior =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExternalInput.expression, ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    rw [← bind_assoc]
    apply bind_next _ _ _ _ _ _ prior
    simp only [pure_bind]
    exact bind_first _ _ _ _ refused
  | externalArguments n F known path calls input before admitted executed =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExternalInput.expression, ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    rw [← bind_assoc]
    apply bind_next _ _ _ _ _ _ executed.targetPrior
    simp only [pure_bind]
    rw [← bind_assoc]
    apply bind_next _ _ _ _ _ _ executed.valuePrior
    exact bind_first _ _ _ _ refused
  | externalAddress n F known path calls input before admitted executed =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExternalInput.expression, ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    rw [← bind_assoc]
    apply bind_next _ _ _ _ _ _ executed.targetPrior
    simp only [pure_bind]
    rw [← bind_assoc]
    apply bind_next _ _ _ _ _ _ executed.valuePrior
    simp only [input.signature]
    apply bind_next _ _ _ _ _ _ executed.argsPrior
    apply bind_next _ _ _ _ _ _ executed.encodedPrior
    apply bind_next _ _ _ _ _ _ executed.instancePrior
    apply bind_next _ _ _ _ _ _ executed.worldPrior
    simp only [executed.codePresent, Bool.false_eq_true, ↓reduceIte]
    apply bind_first
    exact sub_refusal _ _ _ _ refused
  | conditionalTest n F known path calls c yes no before admitted =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    exact bind_first _ _ _ _ refused
  | conditionalYes n F known path calls c yes no before after admitted prior =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    rw [← bind_assoc]
    exact bind_next _ _ _ _ _ _ prior refused
  | conditionalNo n F known path calls c yes no before after admitted prior =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    rw [← bind_assoc]
    exact bind_next _ _ _ _ _ _ prior refused
  | callArguments n F known path calls d signature args before admitted =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    exact bind_first _ _ _ _ refused
  | callCallee n F known path calls d signature args before after values admitted prior =>
    change ((ExpressionStep.run _ _ _ _ _ _ _).run before).1 = _
    simp only [ExpressionStep.run, Family.expressionCalls, Family.arguments,
      admitted_action _ _ _ admitted]
    apply bind_next _ _ _ _ _ _ prior
    apply bind_first
    exact sub_refusal _ _ _ _ refused

end ExpressionRefusal
end Solidity.Source.AssumptionV2.Traversal
