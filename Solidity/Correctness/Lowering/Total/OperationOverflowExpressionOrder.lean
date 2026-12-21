import Solidity.Correctness.Lowering.Total.OperationOverflowEvalLocation

/-! Operand and argument sequencing for the staged expression evaluator. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env} {Γ : Source.RCtx}

/-- The selected pipeline determines execution order, while the result pair
always retains the syntactic left and right positions. -/
def evalStagedPair (child : LocationExpression E Γ) (pipeline : Solidity.Roadmap.Pipeline) :
    Nat → Source.RExpr E Γ σ → Source.RExpr E Γ τ → StoreCopyM E Γ (SRVal E.layout σ × SRVal E.layout τ)
  | 0, _, _ => OptionT.lift (SM.halt (.source .timeout))
  | fuel + 1, left, right =>
    match pipeline with
    | .legacy => do
      let y ← child fuel right
      let x ← child fuel left
      pure (x, y)
    | .viaIR => do
      let x ← child fuel left
      let y ← child fuel right
      pure (x, y)

theorem evalStagedPair_source (child : LocationExpression E Γ) (G : Source.Glob E)
    (F : Source.Fr) (fuel : Nat) (left : Source.RExpr E Γ σ) (right : Source.RExpr E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (childRelated : ∀ {ρ} (e : Source.RExpr E Γ ρ),
      StoreCopyRuns (fun x y => projectR x = some y) (child fuel.pred e)
        (Source.evalE G F fuel.pred e plan known)) :
    StoreCopyRuns (fun x y => projectR x.1 = some y.1 ∧ projectR x.2 = some y.2)
      (evalStagedPair child G.pipeline fuel left right) (Source.evalPair G F fuel left right plan known) := by
  cases fuel with
  | zero => exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel =>
    cases pipeline : G.pipeline with
    | legacy =>
      simp only [evalStagedPair, Source.evalPair, pipeline]
      apply storeCopyBind_source (childRelated right)
      intro sy y hy
      apply storeCopyBind_source (childRelated left)
      intro sx x hx
      exact fun _ _ state => ⟨.ok ⟨hx, hy⟩, state⟩
    | viaIR =>
      simp only [evalStagedPair, Source.evalPair, pipeline]
      apply storeCopyBind_source (childRelated left)
      intro sx x hx
      apply storeCopyBind_source (childRelated right)
      intro sy y hy
      exact fun _ _ state => ⟨.ok ⟨hx, hy⟩, state⟩

/-- Both orders spend one predecessor on list descent. Reverse execution reads
the tail before the head without reversing the typed result positions. -/
def evalStagedArgs (child : LocationExpression E Γ) (reverse : Bool) (fuel : Nat)
    {types : List Source.STy} (args : Source.RArgs E Γ types) : StoreCopyM E Γ (SRVals E.layout types) :=
  match fuel, args with
  | 0, _ => OptionT.lift (SM.halt (.source .timeout))
  | _ + 1, .nil => pure .nil
  | fuel + 1, .cons head tail =>
    if reverse then do
      let rest ← evalStagedArgs child reverse fuel tail
      let first ← child fuel head
      pure (.cons first rest)
    else do
      let first ← child fuel head
      let rest ← evalStagedArgs child reverse fuel tail
      pure (.cons first rest)
termination_by structural fuel

private theorem stagedArgsCons_source {x : SRVal E.layout τ} {y : Source.RVal E.layout τ}
    {xs : SRVals E.layout types} {ys : Source.RVals E.layout types}
    (head : projectR x = some y) (tail : projectRs xs = some ys) :
    StoreCopyRuns (E := E) (Γ := Γ) (fun u v => projectRs u = some v)
      (pure (.cons x xs)) (pure (.cons y ys)) := by
  have same : projectRs (.cons x xs) = some (.cons y ys) := by
    simp only [projectRs, head, tail, bind, Option.bind, pure, Pure.pure]
  exact fun _ _ state => ⟨.ok same, state⟩

/-- Agreement at the same argument-list fuel in each order. The exact
predecessor expression calls are the enclosing evaluator's induction premises. -/
theorem evalStagedArgs_source (child : LocationExpression E Γ) (reverse : Bool)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (args : Source.RArgs E Γ types)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (childRelated : ∀ m, m < fuel → ∀ {ρ} (e : Source.RExpr E Γ ρ),
      StoreCopyRuns (fun x y => projectR x = some y) (child m e) (Source.evalE G F m e plan known)) :
    StoreCopyRuns (fun x y => projectRs x = some y) (evalStagedArgs child reverse fuel args)
      (if reverse then Source.evalArgsRev G F fuel args plan known else Source.evalArgs G F fuel args plan known) := by
  induction fuel generalizing types with
  | zero =>
    cases reverse <;> exact fun _ _ state => ⟨.error .timeout, state⟩
  | succ fuel ih =>
    cases args with
    | nil => cases reverse <;> exact fun _ _ state => ⟨.ok rfl, state⟩
    | cons first rest =>
      have head := childRelated fuel (Nat.lt_succ_self _) first
      have tail := ih rest (fun m h {_} e => childRelated m (Nat.lt_trans h (Nat.lt_succ_self _)) e)
      cases reverse with
      | false =>
        simp only [evalStagedArgs, Source.evalArgs, Bool.false_eq_true, if_false] at ⊢
        simp only [Bool.false_eq_true, if_false] at tail
        apply storeCopyBind_source head
        intro x y h
        apply storeCopyBind_source tail
        intro xs ys hs
        exact stagedArgsCons_source h hs
      | true =>
        simp only [evalStagedArgs, Source.evalArgsRev, if_true] at ⊢
        simp only [if_true] at tail
        apply storeCopyBind_source tail
        intro xs ys hs
        apply storeCopyBind_source head
        intro x y h
        exact stagedArgsCons_source h hs

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
