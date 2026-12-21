import Solidity.Source.AssumptionV2.Stability
import Solidity.Source.AssumptionV2.Provenance

/-! Typed checks for conditional Source event approximation across horizons. -/

namespace Solidity.Examples.Source.AssumptionV2EventHorizon
open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env} {Γ : RCtx} {α : Type}

/-- Composition is typed over the entire operation, not just its trace. -/
theorem compose {a b c : AM E Γ α} (ab : EventApprox a b) (bc : EventApprox b c) :
    EventApprox a c := ab.trans bc

/-- Reflexivity cannot silently omit the event-growth obligation. -/
theorem fixed (action : AM E Γ α) (grows : EventGrow action) :
    EventApprox action action := EventApprox.refl grows

variable {G : Glob E} {program : Program G.prog} {plan : FailureExecution.RuntimePlan}

/-- Equal horizons need no terminal-result assumption. -/
theorem equal_horizons (h : HorizonEventHypotheses G program plan) (n : Nat) :
    FamilyEventApprox (family G program plan n) (family G program plan n) :=
  h.ordered (Nat.le_refl n)

/-- Two successor steps compose with all invocation metadata retained. -/
theorem separated (h : HorizonEventHypotheses G program plan) (n : Nat)
    (call : Traversal.Invocation E Γ α) :
    EventApprox (call.run G program plan n) (call.run G program plan (n + 2)) :=
  h.invocation (by omega) call

/-- Zero fuel still exposes an ordered prefix of the actual later run. -/
theorem timeout_prefix (h : HorizonEventHypotheses G program plan) (m : Nat)
    (call : Traversal.Invocation E Γ α) (before : Solidity.Source.AssumptionV2.State E Γ) :
    ((call.run G program plan 0).run before).1 = .error (.source .timeout) ∧
    ((call.run G program plan 0).run before).2.2.events <+:
      ((call.run G program plan m).run before).2.2.events := by
  refine ⟨?_, h.events (Nat.zero_le m) call before⟩
  cases call <;> rfl

/-- A finite result fixes the result, local environment and global post-state. -/
theorem finite_run (h : HorizonEventHypotheses G program plan) {n m : Nat} (order : n ≤ m)
    (call : Traversal.Invocation E Γ α) (before : Solidity.Source.AssumptionV2.State E Γ)
    (finite : ((call.run G program plan n).run before).1 ≠ .error (.source .timeout)) :
    (call.run G program plan n).run before = (call.run G program plan m).run before :=
  h.run_eq_of_not_timeout order call before finite

/-- Refusal is finite: the exact receipt and complete state must survive. -/
theorem refusal_run (h : HorizonEventHypotheses G program plan) {n m : Nat} (order : n ≤ m)
    (call : Traversal.Invocation E Γ α) (before : Solidity.Source.AssumptionV2.State E Γ)
    (receipt : Refusal E)
    (refused : ((call.run G program plan n).run before).1 = .error (.refused receipt)) :
    (call.run G program plan n).run before = (call.run G program plan m).run before := by
  apply h.run_eq_of_not_timeout order call before
  rw [refused]
  intro impossible
  cases impossible

/-- An actual Boolean callback completes identically at two positive horizons,
without assuming production successor coverage for the whole family. -/
theorem bool_complete (G : Glob E) (F : Fr) (known : Bool)
    (path : List Nat) (calls : List Decl) (before : Solidity.Source.AssumptionV2.State E Γ) :
    let call := Traversal.Invocation.expression F known path calls (.bool true : RExpr E Γ .bool)
    (call.run G (Program.legacy G.prog) none 1).run before =
      (call.run G (Program.legacy G.prog) none 3).run before := by
  cases known <;> rfl

end Solidity.Examples.Source.AssumptionV2EventHorizon

-- Pin the exact trusted set; recompilation detects any added axiom.

/-- info: 'Solidity.Source.AssumptionV2.EventApprox.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.EventApprox.trans

/-- info: 'Solidity.Source.AssumptionV2.EventApprox.run_eq_of_not_timeout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.EventApprox.run_eq_of_not_timeout

/-- info: 'Solidity.Source.AssumptionV2.FamilyEventApprox.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.FamilyEventApprox.refl

/-- info: 'Solidity.Source.AssumptionV2.FamilyEventApprox.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.FamilyEventApprox.trans

/-- info: 'Solidity.Source.AssumptionV2.HorizonEventHypotheses.adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.HorizonEventHypotheses.adjacent

/-- info: 'Solidity.Source.AssumptionV2.HorizonEventHypotheses.grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.HorizonEventHypotheses.grows

/-- info: 'Solidity.Source.AssumptionV2.HorizonEventHypotheses.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.HorizonEventHypotheses.ordered

/-- info: 'Solidity.Source.AssumptionV2.HorizonEventHypotheses.invocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.HorizonEventHypotheses.invocation

/-- info: 'Solidity.Source.AssumptionV2.HorizonEventHypotheses.events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.HorizonEventHypotheses.events

/-- info: 'Solidity.Source.AssumptionV2.HorizonEventHypotheses.run_eq_of_not_timeout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.HorizonEventHypotheses.run_eq_of_not_timeout

/-- info: 'Solidity.Examples.Source.AssumptionV2EventHorizon.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventHorizon.compose

/-- info: 'Solidity.Examples.Source.AssumptionV2EventHorizon.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventHorizon.fixed

/-- info: 'Solidity.Examples.Source.AssumptionV2EventHorizon.equal_horizons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventHorizon.equal_horizons

/-- info: 'Solidity.Examples.Source.AssumptionV2EventHorizon.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventHorizon.separated

/-- info: 'Solidity.Examples.Source.AssumptionV2EventHorizon.timeout_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventHorizon.timeout_prefix

/-- info: 'Solidity.Examples.Source.AssumptionV2EventHorizon.finite_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventHorizon.finite_run

/-- info: 'Solidity.Examples.Source.AssumptionV2EventHorizon.refusal_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventHorizon.refusal_run

/-- info: 'Solidity.Examples.Source.AssumptionV2EventHorizon.bool_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventHorizon.bool_complete
