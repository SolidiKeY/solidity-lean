import Solidity.Correctness.Lowering.Total.OperationOverflowMappingKey
import Solidity.Correctness.Lowering.Total.OperationOverflowLocationWrite

/-! The staged assignment branch of `Source.evalE`. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

/-- The library restriction precedes execution of the expression body. -/
def withStagedCalldata (known : Bool) (ty : Source.STy) (action : StoreCopyM E Γ α) : StoreCopyM E Γ α :=
  if known then action
  else if ty.containsCalldata then OptionT.lift (SM.halt (.source (.stuck "unsupported calldata observation")))
  else action

theorem withStagedCalldata_source {rel : α → β → Prop} (known : Bool) (ty : Source.STy)
    {left : StoreCopyM E Γ α} {right : Source.EM E Γ β} (body : StoreCopyRuns rel left right) :
    StoreCopyRuns rel (withStagedCalldata known ty left) (Source.withLibraryCalldata known ty right) := by
  cases known with
  | true => exact body
  | false =>
    cases available : ty.containsCalldata with
    | false =>
      rw [Source.withLibraryCalldata_noncalldata ty right available]
      simpa only [withStagedCalldata, Bool.false_eq_true, if_false, available] using body
    | true =>
      rw [Source.withLibraryCalldata_unavailable ty right available]
      simp only [withStagedCalldata, Bool.false_eq_true, if_false, available, if_true]
      exact fun _ _ state => ⟨.error (.stuck "unsupported calldata observation"), state⟩

/-- Extract a typed operand without projecting away any retained value. -/
theorem getStagedValue_source {x : SRVal E.layout τ} {y : Source.RVal E.layout τ}
    (related : projectR x = some y) :
    StoreCopyRuns (E := E) (Γ := Γ) (fun v w => project v = some w)
      (OptionT.lift (SM.liftSource (get x))) (Source.getV y) := by
  unfold Source.getV
  exact liftResult_source (get_related related)

/-- Match assignment's RHS, destination, extraction, and write in that order. -/
def evalAssignment (child : LocationExpression E Γ) (F : Source.Fr) (calldataKnown : Bool)
    (fuel : Nat) (loc : Source.RLVal E Γ τ) (rhs : Source.RExpr E Γ τ) : StoreCopyM E Γ (SRVal E.layout τ) :=
  match fuel with
  | 0 => OptionT.lift (SM.halt (.source .timeout))
  | fuel + 1 => withStagedCalldata calldataKnown τ do
    let raw ← child fuel rhs
    let destination ← evalLocation child (mappingKey F) F fuel loc
    let value ← OptionT.lift (SM.liftSource (get raw))
    SM.writeResolvedLocation F fuel destination value
    pure (.val value)

/-- Actual Source assignment, including destination effects before value
extraction and exact fuel for both the location and run-time storage write. -/
theorem evalAssignment_source (child : LocationExpression E Γ)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (loc : Source.RLVal E Γ τ) (rhs : Source.RExpr E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan) (calldataKnown : Bool)
    (childRelated : ∀ m, m < fuel → ∀ {σ} (e : Source.RExpr E Γ σ),
      StoreCopyRuns (fun x y => projectR x = some y) (child m e) (Source.evalE G F m e plan calldataKnown)) :
    StoreCopyRuns (fun x y => projectR x = some y) (evalAssignment child F calldataKnown fuel loc rhs)
      (Source.evalE G F fuel (.assign loc rhs) plan calldataKnown) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    apply withStagedCalldata_source
    apply storeCopyBind_source (childRelated fuel (Nat.lt_succ_self _) rhs)
    intro raw original rawRelated
    apply storeCopyBind_source (evalLocation_withKeys_source child G F fuel loc plan calldataKnown
      (fun e => childRelated fuel.pred (Nat.lt_of_le_of_lt (Nat.pred_le _) (Nat.lt_succ_self _)) e))
    intro x y location
    subst y
    apply storeCopyBind_source (getStagedValue_source rawRelated)
    intro value sourceValue valueRelated
    apply storeCopyBind_source (writeResolvedLocation_source F fuel x valueRelated)
    intro _ _ _
    have scalar : projectR (SRVal.val value) = some (.val sourceValue) :=
      congrArg (fun result : Option (Source.Val E.layout τ) => result.map Source.RVal.val) valueRelated
    exact fun _ _ state => ⟨.ok scalar, state⟩

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
