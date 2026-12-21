import Solidity.Source.AssumptionV2.Stability
import Solidity.Source.AssumptionV2.Provenance

namespace Solidity.Examples.Source.AssumptionV2EventCallbacks
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

/-- Solidity `true`: the actual recursive expression callback at the first
horizon grows events at every state, including pre-existing event traces. -/
theorem bool_growth {E Γ} (G : Glob E) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) :
    EventGrow ((Invocation.expression F known path calls (.bool true : RExpr E Γ .bool)).run
      G (Program.legacy G.prog) none 1) := by
  intro before
  cases known <;> exact List.prefix_refl _

/-- Solidity `true` inside a local scope: zero fuel times out, while the first
horizon evaluates the real callback and returns its typed local environment. -/
theorem scoped_bool {E Γ Δ} (G : Glob E) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) (locals : Locals E.layout Δ) :
    let invocation := Invocation.expression F known path calls (.bool true : RExpr E Δ .bool)
    EventApprox (AM.sub (Γ := Γ) locals (invocation.run G (Program.legacy G.prog) none 0))
      (AM.sub locals (invocation.run G (Program.legacy G.prog) none 1)) := by
  intro invocation
  apply EventApprox.sub
  exact EventApprox.from_timeout (bool_growth G F known path calls)

/-- A false actual Boolean callback makes the production guard refuse, without
losing its events; growth needs no whole-family approximation theorem. -/
theorem false_guard_growth {E Γ} (G : Glob E) (F : Fr) (point : Point E Γ)
    (same : point.site.guard.expression = (.bool false : RExpr E Γ .bool)) :
    EventGrow (AM.check
      (fun e => AM.lift (do
        let .bool value ← getV (← evalE G F 1 e)
        pure value)) point) := by
  apply EventGrow.check
  rw [same]
  intro before
  exact List.prefix_refl _

/-- Solidity `false` in a nested scope refuses at the actual guard. The receipt
retains inner locals, while the returned state restores outer locals verbatim. -/
theorem scoped_false_refusal {E Γ Δ} (G : Glob E) (F : Fr) (point : Point E Δ)
    (same : point.site.guard.expression = (.bool false : RExpr E Δ .bool))
    (outer : Locals E.layout Γ) (locals : Locals E.layout Δ) (state : St E) :
    let evaluate := fun (e : RExpr E Δ .bool) => do
      let value ← (Invocation.expression F true [] [] e).run G (Program.legacy G.prog) none 1
      let .bool value ← AM.lift (getV value)
      pure value
    (AM.sub locals (AM.check evaluate point)).run (outer, state) =
      (.error (.refused ⟨Δ, point, (locals, state), (locals, state)⟩), (outer, state)) := by
  intro evaluate
  simp only [AM.sub, AM.check, ExceptT.run, ExceptT.mk, same]
  rfl

/-- Solidity `true` through the staged base interface: a branch owner's grown
successor supplies the zero-to-first comparison for an actual scoped callback,
with the supplied program, resource plan, call metadata and initial state. -/
theorem grown_scoped_callback {E Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) (locals : Locals E.layout Δ)
    (before : Solidity.Source.AssumptionV2.State E Γ)
    (grows : FamilyEventGrow (Family.successor G program plan 0 Family.zero)) :
    let invocation := Invocation.expression F known path calls (.bool true : RExpr E Δ .bool)
    ((AM.sub locals (invocation.run G program plan 0)).run before).2.2.events <+:
      ((AM.sub locals (invocation.run G program plan 1)).run before).2.2.events := by
  intro invocation
  have callbacks := FamilyEventApprox.callback
    (FamilyEventApprox.zero_to_first G program plan grows) invocation
  have actual : EventApprox (invocation.run G program plan 0)
      (invocation.run G program plan 1) := by
    simpa only [Invocation.inFamily_actual] using callbacks
  exact (EventApprox.sub locals actual).events before

end Solidity.Examples.Source.AssumptionV2EventCallbacks
