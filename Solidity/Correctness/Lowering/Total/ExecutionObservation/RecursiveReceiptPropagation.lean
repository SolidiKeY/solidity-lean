import Solidity.Source.AssumptionV2.LoopTraversal
import Solidity.Source.AssumptionV2.Traversal

/-! Child-to-parent propagation from selected evaluator edges and exact child refusal. -/
namespace Solidity.Source.AssumptionV2.Traversal

private theorem match_refuses {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run before).1 = .error (.refused receipt)) :
    (match action.run before with
     | (.ok value, after) => (next value).run after
     | (.error why, after) => (.error why, after)).1 = .error (.refused receipt) := by
  rcases step : action.run before with ⟨result, after⟩
  rw [step] at refused
  change result = _ at refused
  cases refused
  rfl

private theorem bind_refuses_first {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run before).1 = .error (.refused receipt)) :
    ((action >>= next).run before).1 = .error (.refused receipt) := by
  rw [AM.run_bind]
  exact match_refuses action next before receipt refused

private theorem sub_refuses {E Γ Δ α} (locals : Locals E.layout Δ) (action : AM E Δ α)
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

/-- A real selected condition, body, post or recurrence refusal is returned by
 the parent iteration with the same receipt before any later action. -/
theorem loop_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : LoopEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | condition n F known path calls nps ph expression post body locals before =>
    change ((ForStep.run ((family G program plan n).forCalls known) F nps ph path calls
      (.some expression) post body locals).run before).1 = _
    unfold ForStep.run
    apply bind_refuses_first
    exact sub_refuses locals _ before receipt refused
  | body n F known path calls nps ph cond post body locals next before after guard =>
    change ((ForStep.run ((family G program plan n).forCalls known) F nps ph path calls
      cond post body locals).run before).1 = _
    cases guard with
    | absent =>
      simp only [ForStep.run, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact bind_refuses_first _ _ _ _ refused
    | present e v next middle after go evaluation lookup =>
      simp only [ForStep.run, AM.run_bind, evaluation, lookup, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      apply match_refuses
      exact refused
  | post n F known path calls nps ph cond expression body locals guarded next before middle after guard progress =>
    change ((ForStep.run ((family G program plan n).forCalls known) F nps ph path calls
      cond (.some expression) body locals).run before).1 = _
    cases guard <;> cases progress <;>
      simp only [ForStep.run, AM.run_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, *] <;>
      apply match_refuses <;>
      exact sub_refuses next _ after receipt refused
  | recurrence n F known path calls nps ph cond post body locals guarded next final before middle after last guard progress posted =>
    change ((ForStep.run ((family G program plan n).forCalls known) F nps ph path calls
      cond post body locals).run before).1 = _
    cases guard <;> cases progress <;> cases posted <;>
      simp only [ForStep.run, AM.run_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, *] <;>
      exact refused

/-- A successfully entered typed internal child exports a refusal before
 any return conversion, with the original dispatched frame and receipt. -/
theorem internal_refusal_propagates {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (selected : InternalEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  unfold Config.Refused Config.run at refused ⊢
  cases selected with
  | body n F known path calls d values rs before after b rv found initialized frame =>
      change ((InternalStep.run G F n known ((family G program plan n).bodyCall G program calls)
        path d values rs).run before).1 = _
      unfold InternalStep.run
      split
      · rename_i missing
        rw [found] at missing
        cases missing
      · rename_i actual foundActual
        have same : actual = b := Option.some.inj (foundActual.symm.trans found)
        subst actual
        simp only [AM.run_bind, initialized, dif_pos frame]
        apply match_refuses
        exact refused

end Solidity.Source.AssumptionV2.Traversal
