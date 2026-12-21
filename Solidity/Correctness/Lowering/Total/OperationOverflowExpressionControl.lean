import Solidity.Correctness.Lowering.Total.OperationOverflowExpressionAssignment

/-! The staged conditional and logical short-circuit branches of `Source.evalE`. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

private def expressionHalt (h : Source.Halt) : StoreCopyM E Γ α := OptionT.lift (SM.halt (.source h))

/-- Read the condition once and evaluate only the selected branch. -/
def evalConditional (child : LocationExpression E Γ) (known : Bool) :
    Nat → Source.RExpr E Γ .bool → Source.RExpr E Γ τ → Source.RExpr E Γ τ → StoreCopyM E Γ (SRVal E.layout τ)
  | 0, _, _, _ => expressionHalt .timeout
  | fuel + 1, condition, onTrue, onFalse => withStagedCalldata known τ do
    match ← OptionT.lift (SM.liftSource (get (← child fuel condition))) with
    | .original (.bool true) => child fuel onTrue
    | _ => child fuel onFalse

/-- Like `Source.Val.key`, retain the full scalar key, using the native value
when an integer is awaiting a checked narrowing operation. -/
def stagedScalarKey : SVal D τ → Option Int
  | .original v => v.key
  | .wideInt _ v => v.key
  | .udvt v => stagedScalarKey v

theorem stagedScalarKey_source {x : SVal D τ} {y : Source.Val D τ}
    (related : project x = some y) : stagedScalarKey x = y.key := by
  induction x with
  | original v =>
    rw [show SVal.original v = embed v from rfl, project_embed, Option.some.injEq] at related
    subst y
    rfl
  | wideInt sg native =>
    cases native with
    | int n bounded =>
      simp only [project] at related
      split at related
      · have same := Option.some.inj related
        subst y
        rfl
      · contradiction
    | memRef impossible _ | storRef impossible _ | cdRef impossible _ _ => cases impossible
  | udvt v ih =>
    simp only [project] at related
    cases p : project v with
    | none => simp only [p, Option.map_none, reduceCtorEq] at related
    | some w =>
      simp only [p, Option.map_some, Option.some.injEq] at related
      subst y
      exact ih p

private def logicalOperator (conjunction : Bool) : Source.BinOp := if conjunction then .and else .or

private def logicalStop (op : Source.BinOp) (key : Int) : Bool :=
  (op = .and && key = 0) || (op = .or && key = 1)

/-- The selected logical operation evaluates its right operand only when the
left operand's actual key does not short-circuit. -/
def evalShortCircuit (child : LocationExpression E Γ) (known conjunction : Bool) :
    Nat → Source.RExpr E Γ τ → Source.RExpr E Γ τ → StoreCopyM E Γ (SRVal E.layout τ)
  | 0, _, _ => expressionHalt .timeout
  | fuel + 1, left, right => withStagedCalldata known τ do
    let x ← OptionT.lift (SM.liftSource (get (← child fuel left)))
    match stagedScalarKey x with
    | none => expressionHalt (.stuck "logical operand")
    | some key =>
      if logicalStop (logicalOperator conjunction) key then pure (.val x)
      else do
        let y ← OptionT.lift (SM.liftSource (get (← child fuel right)))
        pure (.val y)

theorem evalConditional_source (child : LocationExpression E Γ)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (condition : Source.RExpr E Γ .bool) (onTrue onFalse : Source.RExpr E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (childRelated : ∀ {σ} (e : Source.RExpr E Γ σ),
      StoreCopyRuns (fun x y => projectR x = some y) (child fuel.pred e)
        (Source.evalE G F fuel.pred e plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y) (evalConditional child known fuel condition onTrue onFalse)
      (Source.evalE G F fuel (.cond condition onTrue onFalse) plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    apply withStagedCalldata_source
    apply storeCopyBind_source (childRelated condition)
    intro x y raw
    apply storeCopyBind_source (getStagedValue_source raw)
    intro value original related
    cases value with
    | original v =>
      rw [show SVal.original v = embed v from rfl, project_embed, Option.some.injEq] at related
      subst original
      cases v with
      | bool b =>
        cases b with
        | false => exact childRelated onFalse
        | true => exact childRelated onTrue
      | memRef impossible _ | storRef impossible _ | cdRef impossible _ _ => cases impossible

private theorem pureExtractedValue_source {x : SVal E.layout τ} {y : Source.Val E.layout τ}
    (related : project x = some y) :
    StoreCopyRuns (E := E) (Γ := Γ) (fun u v => projectR u = some v)
      (pure (.val x)) (pure (.val y)) := by
  have result : projectR (SRVal.val x) = some (.val y) :=
    congrArg (fun value : Option (Source.Val E.layout τ) => value.map Source.RVal.val) related
  exact fun _ _ state => ⟨.ok result, state⟩

private def sourceLogicalBody (op : Source.BinOp) (left right : Source.EM E Γ (Source.RVal E.layout τ)) :
    Source.EM E Γ (Source.RVal E.layout τ) := do
  let x ← Source.getV (← left)
  match x.key with
  | some key =>
    if logicalStop op key then return .val x
    else return .val (← Source.getV (← right))
  | none => Source.EM.halt (.stuck "logical operand")

private theorem sourceLogical_successor (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (conjunction : Bool) (left right : Source.RExpr E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    Source.evalE G F (fuel + 1) (.binary (logicalOperator conjunction) left right) plan known =
      Source.withLibraryCalldata known τ (sourceLogicalBody (logicalOperator conjunction)
        (Source.evalE G F fuel left plan known) (Source.evalE G F fuel right plan known)) := by
  have logical : ((logicalOperator conjunction = .and) || (logicalOperator conjunction = .or)) = true := by
    cases conjunction <;> decide
  rw [Source.evalE.eq_16]
  simp only [logical, if_true, sourceLogicalBody, logicalStop]
  apply congrArg (Source.withLibraryCalldata known τ)
  apply congrArg (fun next => Source.evalE G F fuel left plan known >>= next)
  funext raw
  apply congrArg (fun next => Source.getV raw >>= next)
  funext value
  cases value.key <;> rfl

/-- The branch proof covers both logical operators, including non-boolean
operands admitted by the intrinsic expression type and their exact errors. -/
theorem evalShortCircuit_source (child : LocationExpression E Γ) (conjunction : Bool)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (left right : Source.RExpr E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (childRelated : ∀ {σ} (e : Source.RExpr E Γ σ),
      StoreCopyRuns (fun x y => projectR x = some y) (child fuel.pred e)
        (Source.evalE G F fuel.pred e plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y) (evalShortCircuit child known conjunction fuel left right)
      (Source.evalE G F fuel (.binary (logicalOperator conjunction) left right) plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    rw [sourceLogical_successor]
    apply withStagedCalldata_source
    unfold sourceLogicalBody
    apply storeCopyBind_source (childRelated left)
    intro x y raw
    apply storeCopyBind_source (getStagedValue_source raw)
    intro first original related
    change StoreCopyRuns (Γ := Γ) (fun u v => projectR u = some v)
      (match stagedScalarKey first with
       | none => expressionHalt (.stuck "logical operand")
       | some key => if logicalStop (logicalOperator conjunction) key then pure (.val first)
         else do
           let y ← OptionT.lift (SM.liftSource (get (← child fuel right)))
           pure (.val y))
      (match original.key with
       | some key => if logicalStop (logicalOperator conjunction) key then pure (.val original)
         else do pure (.val (← Source.getV (← Source.evalE G F fuel right plan known)))
       | none => Source.EM.halt (.stuck "logical operand"))
    rw [stagedScalarKey_source related]
    cases original.key with
    | none => exact fun _ _ state => ⟨.error (.stuck "logical operand"), state⟩
    | some key =>
      by_cases stop : logicalStop (logicalOperator conjunction) key
      · simp only [if_pos stop]
        exact pureExtractedValue_source related
      · simp only [if_neg stop]
        apply storeCopyBind_source (childRelated right)
        intro x y raw
        apply storeCopyBind_source (getStagedValue_source raw)
        intro x y related
        exact pureExtractedValue_source related

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
