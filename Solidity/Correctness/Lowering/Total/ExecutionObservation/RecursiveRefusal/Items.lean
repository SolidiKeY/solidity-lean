import Solidity.Source.AssumptionV2.Traversal

/-! Exact upward propagation along the published item-sequence edges. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

private theorem bind_refused {E Γ α β} (action : AM E Γ α) (next : α → AM E Γ β)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run before).1 = .error (.refused receipt)) :
    ((action >>= next).run before).1 = .error (.refused receipt) := by
  rw [AM.run_bind]
  rcases h : action.run before with ⟨result, after⟩
  rw [h] at refused
  cases refused
  rfl

private theorem sub_refused {E Γ Δ α} (locals : Locals E.layout Δ) (action : AM E Δ α)
    (before : State E Γ) (receipt : Refusal E)
    (refused : (action.run (locals, before.2)).1 = .error (.refused receipt)) :
    ((AM.sub locals action).run before).1 = .error (.refused receipt) := by
  rcases h : action.run (locals, before.2) with ⟨result, after⟩
  rw [h] at refused
  cases refused
  simp only [ExceptT.run] at h
  simp only [AM.sub, ExceptT.run, ExceptT.mk, h]

/-- Every published item edge transports the actual child's receipt unchanged.
Tail cases use the edge's exact successful prefix, including local restoration. -/
theorem itemsEdge_refused {E} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {parent child : Config E} {receipt : Refusal E}
    (edge : ItemsEdge G program plan parent child)
    (refused : child.Refused G program plan receipt) :
    parent.Refused G program plan receipt := by
  cases edge with
  | statement n F known path calls nps ph parent first rest shape locals before =>
    have actual : ((ItemsStep.stmt ((family G program plan n).itemsCalls known)
        F nps ph path calls first rest locals).run before).1 = .error (.refused receipt) :=
      bind_refused _ _ before receipt refused
    cases shape <;> exact actual
  | rest n F known path calls nps ph parent first rest shape locals next before after prior =>
    have actual : ((ItemsStep.stmt ((family G program plan n).itemsCalls known)
        F nps ph path calls first rest locals).run before).1 = .error (.refused receipt) := by
      simp only [ItemsStep.stmt, Family.itemsCalls, Family.blockCalls]
      rw [AM.run_bind, prior]
      exact bind_refused _ _ after receipt refused
    cases shape <;> exact actual
  | unchecked n F known path calls nps ph parent inner rest shape locals before =>
    have actual : ((ItemsStep.unchecked ((family G program plan n).itemsCalls known)
        F nps ph path calls inner rest locals).run before).1 = .error (.refused receipt) :=
      bind_refused _ _ before receipt refused
    cases shape <;> exact actual
  | uncheckedRest n F known path calls nps ph parent inner rest shape locals restored next before after prior restore =>
    have actual : ((ItemsStep.unchecked ((family G program plan n).itemsCalls known)
        F nps ph path calls inner rest locals).run before).1 = .error (.refused receipt) := by
      simp only [ItemsStep.unchecked, Family.itemsCalls, AM.run_bind, prior]
      simp only [AM.lift, Solidity.Source.EM.lift, ExceptT.run, ExceptT.mk, restore, AM.inject]
      exact refused
    cases shape <;> exact actual
  | guard n F known path calls nps ph guard next locals before =>
    have boolean : ((((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls
        guard.expression).run (locals, before.2)).1 = .error (.refused receipt) :=
      bind_refused _ _ _ receipt refused
    have checked : ((AM.check (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls)
        (point G plan F known nps ph path calls (.items guard next))).run
        (locals, before.2)).1 = .error (.refused receipt) := by
      rcases h : ((((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls
        guard.expression).run (locals, before.2)) with ⟨result, after⟩
      rw [h] at boolean
      cases boolean
      simp only [ExceptT.run] at h
      simp only [AM.check, point, Site.guard, ExceptT.run, ExceptT.mk, h]
    exact bind_refused _ _ before receipt (sub_refused locals _ before receipt checked)
  | next n F known path calls nps ph guard next locals afterLocals before after prior =>
    change ((AM.sub locals (AM.check (((family G program plan n).blockCalls known).boolean F (path ++ [0]) calls)
      (point G plan F known nps ph path calls (.items guard next))) >>= fun result =>
        (family G program plan n).items F known (path ++ [1]) calls nps ph next result.2).run before).1 = _
    rw [AM.run_bind, prior]
    exact refused

end Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal
