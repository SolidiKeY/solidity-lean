import Solidity.Correctness.Lowering.Total.OperationOverflowExpressionControl
import Solidity.Correctness.Lowering.Total.OperationOverflowExpressionOrder

/-! Native scalar and rational comparisons in the staged expression evaluator. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

/-- Compare the native keys, including retained integers outside their declared
narrow type. A missing key and an unsupported comparison keep distinct errors. -/
def compareStagedValues (op : Source.BinOp) (left right : SVal D τ) : Source.R Bool :=
  match stagedScalarKey left, stagedScalarKey right with
  | some x, some y =>
    match op with
    | .lt => pure (decide (x < y))
    | .gt => pure (decide (y < x))
    | .le => pure (decide (x ≤ y))
    | .ge => pure (decide (y ≤ x))
    | .eq => pure (decide (x = y))
    | .ne => pure (decide (x ≠ y))
    | _ => Source.stuck "not a comparison"
  | _, _ => Source.stuck "values without order"

theorem compareStagedValues_source (op : Source.BinOp) {left right : SVal D τ}
    {originalLeft originalRight : Source.Val D τ}
    (hl : project left = some originalLeft) (hr : project right = some originalRight) :
    compareStagedValues op left right = Source.cmpVal op originalLeft originalRight := by
  simp only [compareStagedValues, Source.cmpVal, stagedScalarKey_source hl, stagedScalarKey_source hr]
  cases originalLeft.key <;> cases originalRight.key <;> rfl

private def stageComparisonResult (action : Source.R Bool) : StoreCopyM E Γ (SRVal E.layout .bool) := do
  let result ← OptionT.lift (SM.liftSource action)
  pure (.val (embed (.bool result)))

private theorem stageComparisonResult_source (action : Source.R Bool) :
    StoreCopyRuns (E := E) (Γ := Γ) (fun x y => projectR x = some y)
      (stageComparisonResult action) (do pure (.val (.bool (← Source.EM.lift action)))) := by
  cases action with
  | error h => exact fun _ _ state => ⟨.error h, state⟩
  | ok v => exact fun _ _ state => ⟨.ok (projectR_embedR (.val (.bool v))), state⟩

/-- Pair execution follows the selected compiler pipeline. Only after both raw
operands arrive does extraction run from left to right. -/
def evalComparison (child : LocationExpression E Γ) (pipeline : Solidity.Roadmap.Pipeline) (known : Bool)
    (fuel : Nat) (op : Source.BinOp) (left right : Source.RExpr E Γ τ) : StoreCopyM E Γ (SRVal E.layout .bool) :=
  match fuel with
  | 0 => OptionT.lift (SM.halt (.source .timeout))
  | fuel + 1 => withStagedCalldata known .bool do
    let (a, b) ← evalStagedPair child pipeline fuel left right
    let av ← OptionT.lift (SM.liftSource (get a))
    let bv ← OptionT.lift (SM.liftSource (get b))
    stageComparisonResult (compareStagedValues op av bv)

def evalConstantComparison (known : Bool) (fuel : Nat) (op : Source.BinOp) (left right : Source.Q) :
    StoreCopyM E Γ (SRVal E.layout .bool) :=
  match fuel with
  | 0 => OptionT.lift (SM.halt (.source .timeout))
  | _ + 1 => withStagedCalldata known .bool (stageComparisonResult (Source.cmpConst op left right))

/-- The actual Source comparison branch, with the first child or extraction
error returned in its reached state. -/
theorem evalComparison_source (child : LocationExpression E Γ)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (op : Source.BinOp) (left right : Source.RExpr E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (childRelated : ∀ {σ} (e : Source.RExpr E Γ σ),
      StoreCopyRuns (fun x y => projectR x = some y) (child fuel.pred.pred e)
        (Source.evalE G F fuel.pred.pred e plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y) (evalComparison child G.pipeline known fuel op left right)
      (Source.evalE G F fuel (.compare op left right) plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    apply withStagedCalldata_source
    apply storeCopyBind_source (evalStagedPair_source child G F fuel left right plan known childRelated)
    intro staged original operands
    obtain ⟨a, b⟩ := staged
    obtain ⟨originalA, originalB⟩ := original
    obtain ⟨ha, hb⟩ := operands
    apply storeCopyBind_source (getStagedValue_source ha)
    intro av originalAv hav
    apply storeCopyBind_source (getStagedValue_source hb)
    intro bv originalBv hbv
    rw [compareStagedValues_source op hav hbv]
    exact stageComparisonResult_source _

/-- Rational comparisons use Source's exact cross products and supported
comparison operators. The successor does not evaluate any child expression. -/
theorem evalConstantComparison_source (G : Source.Glob E) (F : Source.Fr)
    (known : Bool) (fuel : Nat) (op : Source.BinOp) (left right : Source.Q)
    (plan : Source.FailureExecution.RuntimePlan) :
    StoreCopyRuns (Γ := Γ) (fun x y => projectR x = some y) (evalConstantComparison known fuel op left right)
      (Source.evalE G F fuel (.compareConst op left right) plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    apply withStagedCalldata_source
    exact stageComparisonResult_source _

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
