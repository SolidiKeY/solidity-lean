import Solidity.Source.AssumptionV2.Stability
import Solidity.Source.FailureFrameHorizon

/-! Prefix approximation for the refusal-aware Source operations. A timeout
may reveal additional events at a larger horizon. Any other result retains
the entire returned state and, on refusal, the exact receipt. -/
namespace Solidity.Source.AssumptionV2

variable {E : Env} {Γ Δ : RCtx} {α β : Type}

private def EventsGrow (action : AM E Γ α) : Prop :=
  ∀ before, before.2.events <+: (action.run before).2.2.events

structure EventApprox (first later : AM E Γ α) : Prop where
  growsFirst : EventsGrow first
  growsLater : EventsGrow later
  step : ∀ before,
    ((first.run before).1 = .error (.source .timeout) ∧
      (first.run before).2.2.events <+: (later.run before).2.2.events) ∨
    first.run before = later.run before

namespace EventApprox
variable {first later : AM E Γ α}

/-- The order on events also holds when the earlier evaluation timed out. -/
theorem events (h : EventApprox first later) (before : State E Γ) :
    (first.run before).2.2.events <+: (later.run before).2.2.events := by
  rcases h.step before with ⟨_, tracePrefix⟩ | same
  · exact tracePrefix
  · rw [same]
    exact List.prefix_refl _

private theorem reflexive (grows : EventsGrow first) : EventApprox first first :=
  ⟨grows, grows, fun _ => .inr rfl⟩

private theorem pure (value : α) : EventApprox (pure value : AM E Γ α) (pure value) :=
  reflexive fun _ => List.prefix_refl _

private theorem halt (why : Solidity.Source.Halt) :
    EventApprox (AM.halt why : AM E Γ α) (AM.halt why) :=
  reflexive fun _ => List.prefix_refl _

/-- An unchanged Source operation keeps its original horizon proof after lifting. -/
theorem lift {a b : Solidity.Source.EM E Γ α} (h : Solidity.Source.Approx a b) :
    EventApprox (AM.lift a) (AM.lift b) := by
  refine ⟨h.1, h.2.1, fun before => ?_⟩
  rw [AM.lift_run, AM.lift_run]
  rcases h.2.2 before with ⟨timeout, tracePrefix⟩ | same
  · exact .inl ⟨by simp [AM.inject, timeout], tracePrefix⟩
  · exact .inr (congrArg AM.inject same)

private theorem lift_fixed {a : Solidity.Source.EM E Γ α} (grows : Solidity.Source.Grow a) :
    EventApprox (AM.lift a) (AM.lift a) := lift (Solidity.Source.Approx.refl grows)

private theorem grows_bind {next : α → AM E Γ β}
    (h : EventsGrow first) (tail : ∀ value, EventsGrow (next value)) :
    EventsGrow (first >>= next) := by
  intro before
  rw [AM.run_bind]
  have tracePrefix := h before
  rcases action : first.run before with ⟨result, after⟩
  rw [action] at tracePrefix
  cases result with
  | ok value => exact tracePrefix.trans (tail value after)
  | error _ => exact tracePrefix

/-- Sequential composition retains the actual intermediate state and event order. -/
theorem bind {next next' : α → AM E Γ β}
    (h : EventApprox first later) (tail : ∀ value, EventApprox (next value) (next' value)) :
    EventApprox (first >>= next) (later >>= next') := by
  refine ⟨grows_bind h.growsFirst (fun value => (tail value).growsFirst),
    grows_bind h.growsLater (fun value => (tail value).growsLater), fun before => ?_⟩
  rw [AM.run_bind, AM.run_bind]
  rcases h.step before with ⟨timeout, tracePrefix⟩ | same
  · rcases action : first.run before with ⟨result, after⟩
    rw [action] at timeout tracePrefix
    cases timeout
    refine .inl ⟨rfl, tracePrefix.trans ?_⟩
    rcases later.run before with ⟨result, after⟩
    cases result with
    | ok value => exact (tail value).growsLater after
    | error _ => exact List.prefix_refl _
  · rw [← same]
    rcases first.run before with ⟨result, after⟩
    cases result with
    | ok value => exact (tail value).step after
    | error _ => exact .inr rfl

private theorem check_events (evaluate : RExpr E Γ .bool → AM E Γ Bool) (point : Point E Γ)
    (before : State E Γ) : ((AM.check evaluate point).run before).2.2.events =
      ((evaluate point.site.guard.expression).run before).2.2.events := by
  rcases action : (evaluate point.site.guard.expression).run before with ⟨result, after⟩
  simp only [AM.check, ExceptT.run, ExceptT.mk] at action ⊢
  rw [action]
  cases result with
  | error _ => rfl
  | ok value => cases value <;> rfl

private theorem grows_check (evaluate : RExpr E Γ .bool → AM E Γ Bool) (point : Point E Γ)
    (grows : EventsGrow (evaluate point.site.guard.expression)) : EventsGrow (AM.check evaluate point) := by
  intro before
  rw [check_events]
  exact grows before

/-- A guard keeps the actual prefix, including the state at a false result and
any refusal returned by recursively evaluating the guard. -/
theorem check {evaluate evaluate' : RExpr E Γ .bool → AM E Γ Bool} (point : Point E Γ)
    (h : EventApprox (evaluate point.site.guard.expression) (evaluate' point.site.guard.expression)) :
    EventApprox (AM.check evaluate point) (AM.check evaluate' point) := by
  refine ⟨grows_check evaluate point h.growsFirst, grows_check evaluate' point h.growsLater, fun before => ?_⟩
  rcases h.step before with ⟨timeout, tracePrefix⟩ | same
  · refine .inl ⟨?_, ?_⟩
    · rcases action : (evaluate point.site.guard.expression).run before with ⟨result, after⟩
      rw [action] at timeout
      cases timeout
      simp only [AM.check, ExceptT.run, ExceptT.mk] at action ⊢
      rw [action]
    · rw [check_events, check_events]
      exact tracePrefix
  · right
    simp only [AM.check, ExceptT.run, ExceptT.mk] at same ⊢
    rw [same]

private theorem run_attempt (action : AM E Γ α) (before : State E Γ) :
    (AM.attempt action).run before = match action.run before with
    | (.ok value, after) => (.ok (.ok value), after)
    | (.error (.source why), after) => (.ok (.error why), after)
    | (.error (.refused receipt), after) => (.error (.refused receipt), after) := rfl

private theorem grows_attempt (grows : EventsGrow first) : EventsGrow (AM.attempt first) := by
  intro before
  rw [run_attempt]
  have tracePrefix := grows before
  rcases action : first.run before with ⟨result, after⟩
  rw [action] at tracePrefix
  cases result with
  | ok _ => exact tracePrefix
  | error why => cases why <;> exact tracePrefix

/-- The ordinary catch may handle ordinary errors. A refusal bypasses it, and
an ordinary timeout handler in this comparison leaves its events unchanged. -/
theorem attempt_bind {next next' : Except Solidity.Source.Halt α → AM E Γ β}
    (h : EventApprox first later) (tail : ∀ result, EventApprox (next result) (next' result))
    (keepTimeout : ∀ after, ((next (.error .timeout)).run after).1 = .error (.source .timeout) ∧
      ((next (.error .timeout)).run after).2.2.events = after.2.events) :
    EventApprox (AM.attempt first >>= next) (AM.attempt later >>= next') := by
  refine ⟨grows_bind (grows_attempt h.growsFirst) (fun result => (tail result).growsFirst),
    grows_bind (grows_attempt h.growsLater) (fun result => (tail result).growsLater), fun before => ?_⟩
  rw [AM.run_bind, AM.run_bind, run_attempt, run_attempt]
  rcases h.step before with ⟨timeout, tracePrefix⟩ | same
  · rcases action : first.run before with ⟨result, after⟩
    rw [action] at timeout tracePrefix
    cases timeout
    refine .inl ⟨(keepTimeout after).1, ?_⟩
    change ((next (.error .timeout)).run after).2.2.events <+: _
    rw [(keepTimeout after).2]
    rcases laterAction : later.run before with ⟨result, after'⟩
    rw [laterAction] at tracePrefix
    cases result with
    | ok value => exact tracePrefix.trans ((tail (.ok value)).growsLater after')
    | error why =>
      cases why with
      | source why => exact tracePrefix.trans ((tail (.error why)).growsLater after')
      | refused _ => exact tracePrefix
  · rw [same]
    rcases later.run before with ⟨result, after⟩
    cases result with
    | ok value => exact (tail (.ok value)).step after
    | error why =>
      cases why with
      | source why => exact (tail (.error why)).step after
      | refused _ => exact .inr rfl

/-- The production frame preserves the approximation with all resource plans,
including ordinary cleanup and refusal before cleanup. -/
theorem frame (plan : FailureExecution.RuntimePlan) (h : EventApprox first later) :
    EventApprox (AM.frame plan first) (AM.frame plan later) := by
  cases plan with
  | none => exact h
  | some points =>
    simp only [AM.frame]
    have checked : EventApprox (AM.lift (FailureExecution.check (some points)) : AM E Γ Unit)
        (AM.lift (FailureExecution.check (some points))) :=
      lift_fixed (FailureExecution.check_grow _)
    refine bind checked fun _ => ?_
    refine bind (lift_fixed (Solidity.Source.Grow.modSt _ (fun _ => List.prefix_refl _))) fun _ => ?_
    refine attempt_bind ?_ ?_ (fun _ => ⟨rfl, rfl⟩)
    · exact bind checked (fun _ => bind h (fun value => bind checked (fun _ => pure value)))
    · intro result
      refine bind (lift_fixed (Solidity.Source.Grow.modSt _ (fun _ => List.prefix_refl _))) fun _ => ?_
      cases result with
      | ok value => exact pure value
      | error why => exact halt why

end EventApprox
end Solidity.Source.AssumptionV2
