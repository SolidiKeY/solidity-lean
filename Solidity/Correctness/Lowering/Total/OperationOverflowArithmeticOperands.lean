import Solidity.Correctness.Lowering.Total.OperationOverflowExpressionAssignment
import Solidity.Correctness.Lowering.Total.OperationOverflowExpressionOrder
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Operations

/-! Operand acquisition for the arithmetic cases of `Source.evalE`. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

abbrev ArithmeticExecution (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) :=
  StageOperation E.layout τ → StoreCopyM E Γ (SRVal E.layout τ)

/-- The arithmetic continuation receives a single retained operand after extraction. -/
def evalUnaryArithmetic (child : LocationExpression E Γ) (execute : ArithmeticExecution E Γ τ)
    (known : Bool) (fuel : Nat) (op : Source.PrefixOp) (operand : Source.RExpr E Γ τ) :
    StoreCopyM E Γ (SRVal E.layout τ) :=
  match fuel with
  | 0 => OptionT.lift (SM.halt (.source .timeout))
  | fuel + 1 => withStagedCalldata known τ do
    let value ← OptionT.lift (SM.liftSource (get (← child fuel operand)))
    execute (.unary op value)

/-- The pair follows the selected pipeline. The retained values are extracted
in syntactic order, after both raw values are available. -/
def evalBinaryArithmetic (child : LocationExpression E Γ) (execute : ArithmeticExecution E Γ τ)
    (pipeline : Solidity.Roadmap.Pipeline) (known : Bool) (fuel : Nat) (op : Source.BinOp)
    (left right : Source.RExpr E Γ τ) : StoreCopyM E Γ (SRVal E.layout τ) :=
  match fuel with
  | 0 => OptionT.lift (SM.halt (.source .timeout))
  | fuel + 1 => withStagedCalldata known τ do
    let (a, b) ← evalStagedPair child pipeline fuel left right
    let x ← OptionT.lift (SM.liftSource (get a))
    let y ← OptionT.lift (SM.liftSource (get b))
    execute (.binary op x y)

/-- The right raw value is interpreted as an amount before extracting the
base value, independently of the order in which the operands ran. -/
def evalShiftArithmetic (child : LocationExpression E Γ) (execute : ArithmeticExecution E Γ τ)
    (pipeline : Solidity.Roadmap.Pipeline) (known : Bool) (fuel : Nat) (op : Source.BinOp)
    (base : Source.RExpr E Γ τ) (count : Source.RExpr E Γ σ) : StoreCopyM E Γ (SRVal E.layout τ) :=
  match fuel with
  | 0 => OptionT.lift (SM.halt (.source .timeout))
  | fuel + 1 => withStagedCalldata known τ do
    let (a, b) ← evalStagedPair child pipeline fuel base count
    let k ← OptionT.lift (SM.liftSource (amount b))
    let x ← OptionT.lift (SM.liftSource (get a))
    execute (.shift op k x)

/-- Source's execution of an already evaluated operation, with its exact
arithmetic errors and the ordinary typed result packing. -/
def sourceArithmetic (checked : Bool) (op : Operation E.layout τ) :
    Source.EM E Γ (Source.RVal E.layout τ) := do
  return .val (← Source.EM.lift (op.source checked))

def ArithmeticExecution.agrees (execute : ArithmeticExecution E Γ τ) (checked : Bool) : Prop :=
  ∀ (staged : StageOperation E.layout τ) (source : Operation E.layout τ),
    staged.project = some source →
    StoreCopyRuns (fun x y => projectR x = some y) (execute staged) (sourceArithmetic checked source)

private theorem arithmeticAmount_related {x : SRVal E.layout τ} {y : Source.RVal E.layout τ}
    (h : projectR x = some y) : amount x = y.amount := by
  cases x with
  | val v =>
    cases v with
    | original w =>
      rw [show SRVal.val (SVal.original w) = embedR (.val w) from rfl, projectR_embedR] at h
      cases Option.some.inj h
      exact amount_embedR (.val w)
    | wideInt signed n =>
      cases n with
      | int z bounded =>
        simp only [projectR, project] at h
        split at h
        · cases Option.some.inj h
          rfl
        · contradiction
      | memRef impossible _ => cases impossible
      | storRef impossible _ => cases impossible
      | cdRef impossible _ _ => cases impossible
    | udvt w =>
      simp only [projectR, project] at h
      cases p : project w with
      | none => simp only [p, Option.map_none, reduceCtorEq] at h
      | some v =>
        simp only [p, Option.map_some, Option.some.injEq] at h
        subst y
        rfl
  | const _ | strLit _ | hex _ _ => cases Option.some.inj h; rfl
  | tuple xs =>
    simp only [projectR] at h
    cases p : projectRs xs with
    | none => simp only [p, Option.map_none, reduceCtorEq] at h
    | some ys =>
      simp only [p, Option.map_some, Option.some.injEq] at h
      subst y
      rfl

private theorem arithmeticAmount_source {x : SRVal E.layout τ} {y : Source.RVal E.layout τ}
    (h : projectR x = some y) :
    StoreCopyRuns (E := E) (Γ := Γ) Eq (OptionT.lift (SM.liftSource (amount x))) (Source.EM.lift y.amount) := by
  rw [arithmeticAmount_related h]
  cases y.amount with
  | ok k => exact fun _ _ related => ⟨.ok rfl, related⟩
  | error e => exact fun _ _ related => ⟨.error e, related⟩

theorem evalUnaryArithmetic_source (child : LocationExpression E Γ) (execute : ArithmeticExecution E Γ τ)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (op : Source.PrefixOp)
    (operand : Source.RExpr E Γ τ) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (arithmetic : execute.agrees F.checked)
    (childRelated : StoreCopyRuns (fun x y => projectR x = some y)
      (child fuel.pred operand) (Source.evalE G F fuel.pred operand plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y) (evalUnaryArithmetic child execute known fuel op operand)
      (Source.evalE G F fuel (.unary op operand) plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    apply withStagedCalldata_source
    apply storeCopyBind_source childRelated
    intro staged original value
    apply storeCopyBind_source (getStagedValue_source value)
    intro x y related
    apply arithmetic (.unary op x) (.unary op y)
    simp only [StageOperation.project, related, Option.map_some]

theorem evalBinaryArithmetic_source (child : LocationExpression E Γ) (execute : ArithmeticExecution E Γ τ)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (op : Source.BinOp) (left right : Source.RExpr E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (ordinary : (decide (op = .and) || decide (op = .or)) = false)
    (arithmetic : execute.agrees F.checked)
    (childRelated : ∀ {ρ} (e : Source.RExpr E Γ ρ),
      StoreCopyRuns (fun x y => projectR x = some y) (child fuel.pred.pred e)
        (Source.evalE G F fuel.pred.pred e plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y) (evalBinaryArithmetic child execute G.pipeline known fuel op left right)
      (Source.evalE G F fuel (.binary op left right) plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    simp only [Source.evalE.eq_16, ordinary, Bool.false_eq_true, if_false]
    apply withStagedCalldata_source
    apply storeCopyBind_source (evalStagedPair_source child G F fuel left right plan known childRelated)
    rintro ⟨a, b⟩ ⟨originalA, originalB⟩ ⟨ha, hb⟩
    apply storeCopyBind_source (getStagedValue_source ha)
    intro x originalX hx
    apply storeCopyBind_source (getStagedValue_source hb)
    intro y originalY hy
    apply arithmetic (.binary op x y) (.binary op originalX originalY)
    simp only [StageOperation.project, hx, hy, bind, Option.bind, pure, Pure.pure]

theorem evalShiftArithmetic_source (child : LocationExpression E Γ) (execute : ArithmeticExecution E Γ τ)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (op : Source.BinOp)
    (base : Source.RExpr E Γ τ) (count : Source.RExpr E Γ σ) (amountType : σ.isAmount = true)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (arithmetic : execute.agrees F.checked)
    (childRelated : ∀ {ρ} (e : Source.RExpr E Γ ρ),
      StoreCopyRuns (fun x y => projectR x = some y) (child fuel.pred.pred e)
        (Source.evalE G F fuel.pred.pred e plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y) (evalShiftArithmetic child execute G.pipeline known fuel op base count)
      (Source.evalE G F fuel (.shiftLike op base count amountType) plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    apply withStagedCalldata_source
    apply storeCopyBind_source (evalStagedPair_source child G F fuel base count plan known childRelated)
    rintro ⟨a, b⟩ ⟨originalA, originalB⟩ ⟨ha, hb⟩
    apply storeCopyBind_source (arithmeticAmount_source hb)
    intro k originalK equal
    subst originalK
    apply storeCopyBind_source (getStagedValue_source ha)
    intro x originalX hx
    apply arithmetic (.shift op k x) (.shift op k originalX)
    simp only [StageOperation.project, hx, Option.map_some]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
