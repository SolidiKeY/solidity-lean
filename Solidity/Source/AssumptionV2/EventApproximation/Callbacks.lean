import Solidity.Source.AssumptionV2.EventApproximation
import Solidity.Source.AssumptionV2.Provenance

/-! Typed callback assumptions for the event induction. Successor cases are
owned by the branch proofs; this interface adds no assumption to the evaluator. -/
namespace Solidity.Source.AssumptionV2

variable {E : Env} {Γ Δ : RCtx} {α : Type}

/-- Event growth, separately typed at the operation's actual local context. -/
def EventGrow (action : AM E Γ α) : Prop :=
  ∀ before, before.2.events <+: (action.run before).2.2.events

namespace EventApprox
/-- A fixed callback can be reused once its event growth has been proved. -/
theorem refl {action : AM E Γ α} (grows : EventGrow action) :
    EventApprox action action := ⟨grows, grows, fun _ => .inr rfl⟩

/-- Zero fuel may approximate any grown operation, without discarding its state. -/
theorem from_timeout {action : AM E Γ α} (grows : EventGrow action) :
    EventApprox (AM.halt .timeout) action :=
  ⟨(fun _ => List.prefix_refl _), grows, fun before => .inl ⟨rfl, grows before⟩⟩

/-- Entering a local scope retains outer locals and the actual returned inner
locals on success, and preserves the exact refusal or ordinary error. -/
theorem sub (locals : Locals E.layout Δ) {first later : AM E Δ α}
    (h : EventApprox first later) :
    EventApprox (AM.sub (Γ := Γ) locals first) (AM.sub locals later) := by
  have growth : ∀ (action : AM E Δ α), EventGrow action →
      EventGrow (AM.sub (Γ := Γ) locals action) := by
    intro action grows
    rintro ⟨outer, state⟩
    have tracePrefix := grows (locals, state)
    rcases actual : action.run (locals, state) with ⟨result, next, after⟩
    rw [actual] at tracePrefix
    simp only [ExceptT.run] at actual
    cases result <;> simpa only [AM.sub, ExceptT.run, ExceptT.mk, actual] using tracePrefix
  refine ⟨growth first h.growsFirst, growth later h.growsLater, ?_⟩
  rintro ⟨outer, state⟩
  rcases h.step (locals, state) with ⟨timeout, tracePrefix⟩ | same
  · left
    rcases actual : first.run (locals, state) with ⟨result, next, after⟩
    rw [actual] at timeout tracePrefix
    cases timeout
    simp only [ExceptT.run] at actual
    refine ⟨?_, ?_⟩
    · simp only [AM.sub, ExceptT.run, ExceptT.mk, actual]
    · rcases other : later.run (locals, state) with ⟨result, next', after'⟩
      rw [other] at tracePrefix
      simp only [ExceptT.run] at other
      cases result <;> simpa only [AM.sub, ExceptT.run, ExceptT.mk, actual, other] using tracePrefix
  · right
    simp only [AM.sub, ExceptT.run, ExceptT.mk] at same ⊢
    rw [same]
end EventApprox

namespace EventGrow
/-- Local scope entry preserves event growth independently of approximation. -/
theorem sub (locals : Locals E.layout Δ) {action : AM E Δ α}
    (h : EventGrow action) : EventGrow (AM.sub (Γ := Γ) locals action) :=
  (EventApprox.sub locals (EventApprox.refl h)).growsFirst

/-- Guard testing preserves event growth, including false guards and refusals. -/
theorem check (evaluate : RExpr E Γ .bool → AM E Γ Bool) (point : Point E Γ)
    (h : EventGrow (evaluate point.site.guard.expression)) :
    EventGrow (AM.check evaluate point) :=
  (EventApprox.check point (EventApprox.refl h)).growsFirst
end EventGrow

/-- Exact typed selection from an arbitrary callback family. No argument is
reconstructed or erased; in particular statements retain their input locals. -/
def Traversal.Invocation.inFamily (ops : Family E) (invocation : Traversal.Invocation E Γ α) : AM E Γ α :=
  match invocation with
  | .expression F known path calls e => ops.expression F known path calls e
  | .pair F known path calls a b => ops.pair F known path calls a b
  | .args F known path calls es => ops.args F known path calls es
  | .converted F known path calls es => ops.converted F known path calls es
  | .reversed F known path calls es => ops.reversed F known path calls es
  | .location F known path calls l => ops.location F known path calls l
  | .builtin F known path calls b es τ => ops.builtin F known path calls b es τ
  | .pay F known path calls a value => ops.pay F known path calls a value
  | .statement F known path calls nps ph s locals => ops.statement F known path calls nps ph s locals
  | .items F known path calls nps ph s locals => ops.items F known path calls nps ph s locals
  | .loop F known path calls nps ph cond post body locals => ops.loop F known path calls nps ph cond post body locals
  | .modifiers F known body decorated mods locals bodyPath modsPath calls => ops.modifiers F known body decorated mods locals bodyPath modsPath calls
  | .internal F known path calls d values rs => ops.internal F known path calls d values rs
  | .library F path calls d values rs => ops.library F path calls d values rs
  | .address F path calls a value input static => ops.address F path calls a value input static
  | .entry path calls a sender value input static c depth saved => ops.entry path calls a sender value input static c depth saved
  | .environment path calls depth static => ops.environment path calls depth static
  | .dispatch F path calls input => ops.dispatch F path calls input

/-- The interface dispatch is definitionally the production dispatch. -/
theorem Traversal.Invocation.inFamily_actual (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (invocation : Traversal.Invocation E Γ α) :
    invocation.inFamily (family G program plan n) = invocation.run G program plan n := by
  cases invocation <;> rfl

/-- Every separately typed callback grows events at its actual input state. -/
def FamilyEventGrow (ops : Family E) : Prop :=
  ∀ {Γ α} (invocation : Traversal.Invocation E Γ α), EventGrow (invocation.inFamily ops)

/-- Common callback hypothesis for the branch groups. Quantification over
Invocation covers every Family field with its exact dependent result type. -/
def FamilyEventApprox (first later : Family E) : Prop :=
  ∀ {Γ α} (invocation : Traversal.Invocation E Γ α),
    EventApprox (invocation.inFamily first) (invocation.inFamily later)

namespace FamilyEventApprox
/-- The earlier callbacks retain their independently typed growth proofs. -/
theorem growsFirst {first later : Family E} (h : FamilyEventApprox first later) :
    FamilyEventGrow first := fun invocation => (h invocation).growsFirst

/-- The later callbacks retain their independently typed growth proofs. -/
theorem growsLater {first later : Family E} (h : FamilyEventApprox first later) :
    FamilyEventGrow later := fun invocation => (h invocation).growsLater

/-- Callback invocation needs only the already handled family hypothesis. -/
theorem callback {first later : Family E} (h : FamilyEventApprox first later)
    (invocation : Traversal.Invocation E Γ α) :
    EventApprox (invocation.inFamily first) (invocation.inFamily later) := h invocation

/-- The interface exposes event prefixes at the original typed state. -/
theorem events {first later : Family E} (h : FamilyEventApprox first later)
    (invocation : Traversal.Invocation E Γ α) (before : State E Γ) :
    ((invocation.inFamily first).run before).2.2.events <+:
      ((invocation.inFamily later).run before).2.2.events := (h invocation).events before

/-- The zero case requires growth of the successor, not its final family proof. -/
theorem zero {later : Family E} (grows : FamilyEventGrow later) :
    FamilyEventApprox Family.zero later := by
  intro Γ α invocation
  have timeout : invocation.inFamily Family.zero = AM.halt .timeout := by
    cases invocation <;> rfl
  rw [timeout]
  exact EventApprox.from_timeout (grows invocation)

/-- Zero-to-first constructor with the actual grown successor. The branch
proofs and final induction retain ownership of all successor comparisons. -/
theorem zero_to_first (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan)
    (grows : FamilyEventGrow (Family.successor G program plan 0 Family.zero)) :
    FamilyEventApprox (family G program plan 0) (family G program plan 1) := zero grows

/-- Connect any proved family comparison to actual evaluation at both horizons. -/
theorem run (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) {n m : Nat}
    (h : FamilyEventApprox (family G program plan n) (family G program plan m))
    (invocation : Traversal.Invocation E Γ α) :
    EventApprox (invocation.run G program plan n) (invocation.run G program plan m) := by
  simpa only [Traversal.Invocation.inFamily_actual] using h invocation
end FamilyEventApprox
end Solidity.Source.AssumptionV2
