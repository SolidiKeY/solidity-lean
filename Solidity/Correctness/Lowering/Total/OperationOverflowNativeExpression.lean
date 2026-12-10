import Solidity.Correctness.Lowering.Total.OperationOverflowNativeArithmetic
import Solidity.Correctness.Lowering.Total.OperationOverflowArithmeticOperands

/-! Native arithmetic closes the ordinary expression branch at the original native width. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {D : Source.Layout} {E : Source.Env} {Γ : Source.RCtx}

/-- At the original native width, transport and projection check the same
bounds. The arithmetic evaluator still consumes the actual staged operand. -/
theorem nativeOperand_eq_project_native {signed : Bool}
    (value : SVal D (.int (native256 signed))) : nativeOperand value = project value := by
  cases value with
  | original v =>
    cases v with
    | int _ _ => rfl
    | memRef impossible _ => cases impossible
    | storRef impossible _ => cases impossible
    | cdRef impossible _ _ => cases impossible
  | wideInt stagedSign v =>
    cases v with
    | int _ _ => rfl
    | memRef impossible _ => cases impossible
    | storRef impossible _ => cases impossible
    | cdRef impossible _ _ => cases impossible

theorem StageOperation.toNative_eq_project_native {signed : Bool} (op : StageOperation D (.int (native256 signed))) :
    op.toNative = op.project := by
  cases op <;> simp only [StageOperation.toNative, StageOperation.project, nativeOperand_eq_project_native] <;> rfl

private theorem projectNativeRaw {signed : Bool} (value : Source.Val D (.int (native256 signed))) :
    projectR (.val (.wideInt (declared := native256 signed) signed value)) = some (.val value) := by
  cases value with
  | int _ bounds => simp only [projectR, project, dif_pos bounds, Option.map_some]
  | memRef impossible _ => cases impossible
  | storRef impossible _ => cases impossible
  | cdRef impossible _ _ => cases impossible

/-- Retain the successful native value in the expression's raw carrier. -/
def executeNativeExpression (checked : Bool) {signed : Bool} :
    ArithmeticExecution E Γ (.int (native256 signed)) := fun op => OptionT.mk do
  let result ← op.evalNativeM checked
  pure (result.map SRVal.val)

/-- The arithmetic continuation of the original-width expression cases is
proved here for both native signednesses, including exact halted states. -/
theorem executeNativeExpression_agrees (checked : Bool) (signed : Bool) :
    (executeNativeExpression (E := E) (Γ := Γ) checked (signed := signed)).agrees checked := by
  intro staged original related s t state
  have run := StageOperation.evalNativeM_run checked staged s
  rw [staged.toNative_eq_project_native, related] at run
  have sourceRun : (Source.EM.lift (original.source checked) : Source.EM E Γ _).run t =
      (original.source checked, t) := by cases original.source checked <;> rfl
  change CopyResult E (fun x y => projectR x = some y)
      ((do
          let result ← staged.evalNativeM checked
          pure (result.map SRVal.val) : SM E Γ _).run s).1
      ((sourceArithmetic checked original).run t).1 ∧
    StorageCopyStateRep
      ((do
          let result ← staged.evalNativeM checked
          pure (result.map SRVal.val) : SM E Γ _).run s).2
      ((sourceArithmetic checked original).run t).2
  rw [sm_bind_run, run, sourceArithmetic, Source.Hoare.run_bind, sourceRun]
  cases h : original.source checked with
  | error why =>
    simp only [h]
    exact ⟨.error why, state⟩
  | ok value =>
    simp only [h]
    exact ⟨.ok (projectNativeRaw value), state⟩

/-- Source's native-width unary branch needs only the actual predecessor
expression correspondence. The evaluated arithmetic itself is concrete. -/
theorem evalNativeUnary_source {signed : Bool} (child : LocationExpression E Γ)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (op : Source.PrefixOp)
    (operand : Source.RExpr E Γ (.int (native256 signed)))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (childRelated : StoreCopyRuns (fun x y => projectR x = some y)
      (child fuel.pred operand) (Source.evalE G F fuel.pred operand plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y)
      (evalUnaryArithmetic child (executeNativeExpression F.checked) known fuel op operand)
      (Source.evalE G F fuel (.unary op operand) plan known) :=
  evalUnaryArithmetic_source child _ G F fuel op operand plan known
    (executeNativeExpression_agrees F.checked signed) childRelated

theorem evalNativeBinary_source {signed : Bool} (child : LocationExpression E Γ)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (op : Source.BinOp)
    (left right : Source.RExpr E Γ (.int (native256 signed)))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (ordinary : (decide (op = .and) || decide (op = .or)) = false)
    (childRelated : ∀ {ρ} (e : Source.RExpr E Γ ρ),
      StoreCopyRuns (fun x y => projectR x = some y) (child fuel.pred.pred e)
        (Source.evalE G F fuel.pred.pred e plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y)
      (evalBinaryArithmetic child (executeNativeExpression F.checked) G.pipeline known fuel op left right)
      (Source.evalE G F fuel (.binary op left right) plan known) :=
  evalBinaryArithmetic_source child _ G F fuel op left right plan known ordinary
    (executeNativeExpression_agrees F.checked signed) childRelated

theorem evalNativeShift_source {signed : Bool} (child : LocationExpression E Γ)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (op : Source.BinOp)
    (base : Source.RExpr E Γ (.int (native256 signed))) (count : Source.RExpr E Γ σ)
    (amountType : σ.isAmount = true) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (childRelated : ∀ {ρ} (e : Source.RExpr E Γ ρ),
      StoreCopyRuns (fun x y => projectR x = some y) (child fuel.pred.pred e)
        (Source.evalE G F fuel.pred.pred e plan known)) :
    StoreCopyRuns (fun x y => projectR x = some y)
      (evalShiftArithmetic child (executeNativeExpression F.checked) G.pipeline known fuel op base count)
      (Source.evalE G F fuel (.shiftLike op base count amountType) plan known) :=
  evalShiftArithmetic_source child _ G F fuel op base count amountType plan known
    (executeNativeExpression_agrees F.checked signed) childRelated

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
