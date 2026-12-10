import Solidity.Source.AssumptionV2.Traversal

/-! Exact propagation through the published operational environment edges. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment
open Solidity.Roadmap
open Solidity.Source Solidity.Source.AssumptionV2
open Solidity.Source.AssumptionV2.Traversal

private theorem bind_refused {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    before receipt (refused : (action.run before).1 = .error (.refused receipt)) :
    ((action >>= next).run before).1 = .error (.refused receipt) := by
  rw [AM.run_bind]
  rcases actual : action.run before with ⟨result, after⟩
  simp only [actual] at refused
  cases refused
  rfl

private theorem attempt_bind {E} (G : Glob E) (program : Program G.prog) plan n
    path calls depth pstatic target sender value input static (next : Outcome → AM E [] Outcome) :
    (environmentAttempt G program plan n path calls depth pstatic target sender value input static >>= next) =
      (if depth ≥ 1024 || (pstatic && value.val ≠ 0) then (pure (.revert []) >>= next) else do
        match ← AM.lift (instanceAt G target) with
        | some contract => do
          let saved ← AM.lift mark
          AM.lift (credit target value)
          let out ← (family G program plan n).entry (path ++ [1]) calls target sender value input
            (static || pstatic) contract (depth+1) saved
          next out
        | none => pure (.revert []) >>= next) := by
  unfold environmentAttempt
  split
  · rfl
  · simp only [bind_assoc]
    apply congrArg
    funext found
    cases found <;> simp only [bind_assoc]

/-- Every actual refused child propagates the identical complete receipt through
credit, entry, and post-reentry continuation, for every runtime plan and state. -/
theorem refused {E} {G : Glob E} {program : Program G.prog} {plan}
    {parent child : Config E} {receipt : Refusal E}
    (edge : EnvironmentEdge G program plan parent child)
    (child_refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  cases edge with
  | credit n path calls depth pstatic target value found before read emitted looked entered snapshot
      readState choice event lookup funds =>
    change ((EnvironmentStep.run G plan ((family G program plan n).addressCalls calls)
      path depth pstatic).run before).1 = _
    simp only [EnvironmentStep.run, AM.run_bind, readState, choice, event, lookup,
      Family.addressCalls]
    cases found <;> simp only [Option.isSome, Bool.false_eq_true, if_false, if_true] at funds ⊢
    all_goals rw [AM.run_bind, funds]; exact child_refused
  | entry n path calls depth pstatic target sender value input static contract saved
      before read emitted looked marked entered snapshot readState choice event allowed lookup marked_eq funds =>
    change ((EnvironmentStep.run G plan ((family G program plan n).addressCalls calls)
      path depth pstatic).run before).1 = _
    simp only [EnvironmentStep.run, AM.run_bind, readState, choice, event, if_neg allowed,
      lookup, marked_eq, funds, Family.addressCalls]
    have propagated := bind_refused _ (fun out => do
      AM.lift (emitEvent (plan := plan) (.reentered out))
      (family G program plan n).environment (path ++ [2]) calls depth pstatic) entered receipt child_refused
    simpa only [AM.run_bind] using propagated
  | reentered n path calls depth pstatic target sender value input static out
      before read emitted returned entered snapshot readState choice event attempt answer =>
    change ((EnvironmentStep.run G plan ((family G program plan n).addressCalls calls)
      path depth pstatic).run before).1 = _
    unfold EnvironmentStep.run
    rw [AM.run_bind, readState]
    simp only [choice]
    rw [AM.run_bind, event]
    have joined : ((environmentAttempt G program plan n path calls depth pstatic target sender value input static >>= fun out => do
        AM.lift (emitEvent (plan := plan) (.reentered out))
        (family G program plan n).environment (path ++ [2]) calls depth pstatic).run emitted).1 = .error (.refused receipt) := by
      simp only [AM.run_bind, attempt, answer]
      exact child_refused
    rw [attempt_bind] at joined
    exact joined

end Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment
