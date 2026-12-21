import Solidity.Correctness.Lowering.Total.OperationOverflowExpressionAssignment
import Solidity.Correctness.Lowering.Total.OperationOverflowExpressionOrder

/-! Tuple construction, length observation and payable conversion in the staged evaluator. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

private def expressionHalt (h : Source.Halt) : StoreCopyM E Γ α := OptionT.lift (SM.halt (.source h))

/-- Evaluate the actual forward argument list at predecessor fuel. -/
def evalTupleValue (child : LocationExpression E Γ) (known : Bool)
    (fuel : Nat) (args : Source.RArgs E Γ types) : StoreCopyM E Γ (SRVal E.layout (.tuple types)) :=
  match fuel with
  | 0 => expressionHalt .timeout
  | fuel + 1 => withStagedCalldata known (.tuple types) do
    let values ← evalStagedArgs child false fuel args
    pure (.tuple values)

theorem evalTupleValue_source (child : LocationExpression E Γ) (G : Source.Glob E)
    (F : Source.Fr) (fuel : Nat) (args : Source.RArgs E Γ types)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (childRelated : ∀ m, m < fuel → ∀ {σ} (e : Source.RExpr E Γ σ),
      StoreCopyRuns (fun x y => projectR x = some y) (child m e) (Source.evalE G F m e plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y) (evalTupleValue child known fuel args)
      (Source.evalE G F fuel (.tuple args) plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    apply withStagedCalldata_source
    apply storeCopyBind_source (evalStagedArgs_source child false G F fuel args plan known
      (fun m h {_} e => childRelated m (Nat.lt_trans h (Nat.lt_succ_self _)) e))
    intro x y related
    have tuple : projectR (SRVal.tuple x) = some (.tuple y) :=
      congrArg (fun values : Option (Source.RVals E.layout types) => values.map Source.RVal.tuple) related
    exact fun _ _ state => ⟨.ok tuple, state⟩

private def stagedLengthResult (τ : Source.STy) (len : Nat) : StoreCopyM E Γ (SRVal E.layout τ) :=
  match τ with
  | .int t => pure (.val (embed (Source.intWrap t len)))
  | _ => expressionHalt (.stuck "length type")

private def sourceLengthResult (τ : Source.STy) (len : Nat) : Source.EM E Γ (Source.RVal E.layout τ) :=
  match τ with
  | .int t => pure (.val (Source.intWrap t len))
  | _ => Source.EM.halt (.stuck "length type")

private theorem stagedLengthResult_source (τ : Source.STy) (len : Nat) :
    StoreCopyRuns (E := E) (Γ := Γ) (fun x y => projectR x = some y)
      (stagedLengthResult τ len) (sourceLengthResult τ len) := by
  cases τ
  case int t => exact fun _ _ state => ⟨.ok (projectR_embedR (.val (Source.intWrap t len))), state⟩
  all_goals exact fun _ _ state => ⟨.error (.stuck "length type"), state⟩

private theorem readLength_source (F : Source.Fr) {x : SVal E.layout τ}
    {y : Source.Val E.layout τ} (h : project x = some y) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (OptionT.mk (SM.lengthOfResolved F x)) (Source.lengthOf F y) := by
  intro s t state
  obtain ⟨result, reached⟩ := lengthOfResolved_source F s t state h
  obtain ⟨staged, original⟩ := Prod.mk.inj reached
  change CopyResult E Eq ((SM.lengthOfResolved F x).run s).1 ((Source.lengthOf F y).run t).1 ∧
    StorageCopyStateRep ((SM.lengthOfResolved F x).run s).2 ((Source.lengthOf F y).run t).2
  rw [staged, original, result]
  cases ((Source.lengthOf F y).run t).1 with
  | error e => exact ⟨.error e, state⟩
  | ok len => exact ⟨.ok rfl, state⟩

/-- Observe the reached reference length and wrap it at the actual result type. -/
def evalLengthValue (child : LocationExpression E Γ) (F : Source.Fr) (known : Bool)
    (fuel : Nat) (resultType : Source.STy) (expression : Source.RExpr E Γ τ) :
    StoreCopyM E Γ (SRVal E.layout resultType) :=
  match fuel with
  | 0 => expressionHalt .timeout
  | fuel + 1 => withStagedCalldata known resultType do
    let operand ← OptionT.lift (SM.liftSource (get (← child fuel expression)))
    let len ← OptionT.mk (SM.lengthOfResolved F operand)
    stagedLengthResult resultType len

theorem evalLengthValue_source (child : LocationExpression E Γ) (G : Source.Glob E)
    (F : Source.Fr) (fuel : Nat) (expression : Source.RExpr E Γ τ) (typed : τ.lengthTy = some ρ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (childRelated : StoreCopyRuns (fun x y => projectR x = some y) (child fuel.pred expression)
      (Source.evalE G F fuel.pred expression plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y) (evalLengthValue child F known fuel ρ expression)
      (Source.evalE G F fuel (.length expression typed) plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    apply withStagedCalldata_source
    apply storeCopyBind_source childRelated
    intro x y raw
    apply storeCopyBind_source (getStagedValue_source raw)
    intro u v value
    apply storeCopyBind_source (readLength_source F value)
    intro l r same
    subst r
    cases ρ
    case int t => exact stagedLengthResult_source (.int t) l
    all_goals exact fun _ _ state => ⟨.error (.stuck "length type"), state⟩

private def stagedPayable : SVal E.layout τ → StoreCopyM E Γ (SRVal E.layout (.address true))
  | .original (.address addr) | .original (.contract addr) => pure (.val (embed (.address addr)))
  | _ => expressionHalt (.stuck "payable")

private def sourcePayable : Source.Val E.layout τ → Source.EM E Γ (Source.RVal E.layout (.address true))
  | .address addr | .contract addr => pure (.val (.address addr))
  | _ => Source.EM.halt (.stuck "payable")

private theorem stagedPayable_source {x : SVal E.layout τ} {y : Source.Val E.layout τ}
    (related : project x = some y) :
    StoreCopyRuns (E := E) (Γ := Γ) (fun x y => projectR x = some y) (stagedPayable x) (sourcePayable y) := by
  cases x with
  | original v =>
    rw [show SVal.original v = embed v from rfl, project_embed, Option.some.injEq] at related
    subst y
    cases τ <;> cases v <;> first
      | exact fun _ _ state => ⟨.ok rfl, state⟩
      | exact fun _ _ state => ⟨.error (.stuck "payable"), state⟩
  | wideInt sg native =>
    cases y with
    | int _ _ => exact fun _ _ state => ⟨.error (.stuck "payable"), state⟩
    | memRef impossible _ | storRef impossible _ | cdRef impossible _ _ => cases impossible
  | udvt wrapped =>
    cases y with
    | udvt _ => exact fun _ _ state => ⟨.error (.stuck "payable"), state⟩
    | memRef impossible _ | storRef impossible _ | cdRef impossible _ _ => cases impossible

/-- Convert an address or contract to a payable address, or retain Source's
exact error for other values. -/
def evalPayableValue (child : LocationExpression E Γ) (known : Bool)
    (fuel : Nat) (expression : Source.RExpr E Γ τ) : StoreCopyM E Γ (SRVal E.layout (.address true)) :=
  match fuel with
  | 0 => expressionHalt .timeout
  | fuel + 1 => withStagedCalldata known (.address true) do
    let operand ← OptionT.lift (SM.liftSource (get (← child fuel expression)))
    stagedPayable operand

private theorem sourcePayable_successor (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (expression : Source.RExpr E Γ τ) (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    Source.evalE G F (fuel + 1) (.payable expression) plan known =
      Source.withLibraryCalldata known (.address true) (do
        let operand ← Source.getV (← Source.evalE G F fuel expression plan known)
        sourcePayable operand) := by
  rw [Source.evalE.eq_27]
  apply congrArg (Source.withLibraryCalldata known (.address true))
  apply congrArg (fun next => Source.evalE G F fuel expression plan known >>= next)
  funext raw
  apply congrArg (fun next => Source.getV raw >>= next)
  funext value
  cases τ <;> cases value <;> rfl

theorem evalPayableValue_source (child : LocationExpression E Γ) (G : Source.Glob E)
    (F : Source.Fr) (fuel : Nat) (expression : Source.RExpr E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (childRelated : StoreCopyRuns (fun x y => projectR x = some y) (child fuel.pred expression)
      (Source.evalE G F fuel.pred expression plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y) (evalPayableValue child known fuel expression)
      (Source.evalE G F fuel (.payable expression) plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    rw [sourcePayable_successor]
    apply withStagedCalldata_source
    apply storeCopyBind_source childRelated
    intro x y raw
    apply storeCopyBind_source (getStagedValue_source raw)
    intro u v value
    exact stagedPayable_source value

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
