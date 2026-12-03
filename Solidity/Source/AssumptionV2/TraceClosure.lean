import Solidity.Source.AssumptionV2.Provenance

/-! Finite refusal paths over a supplied typed edge relation. The one-step
inversion interface is an obligation for the aggregate owner, not an assumption
added to Source execution. -/
namespace Solidity.Source.AssumptionV2.Traversal

variable {E : Env} {G : Glob E} {program : Program G.prog}
  {plan : FailureExecution.RuntimePlan}

/-- Every visit retains actual refusal of the same receipt. Fuel drops exactly
once per supplied edge; termination records the existing semantic Leaf. -/
inductive Trace (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (Edge : Config E → Config E → Prop)
    (receipt : Refusal E) : Config E → Config E → Nat → Prop where
  | leaf {terminal} (created : Leaf G program plan terminal receipt) :
      Trace G program plan Edge receipt terminal terminal 0
  | step {parent child terminal count}
      (parentRefused : parent.Refused G program plan receipt)
      (childRefused : child.Refused G program plan receipt)
      (edge : Edge parent child) (fuel : child.fuel + 1 = parent.fuel)
      (rest : Trace G program plan Edge receipt child terminal count) :
      Trace G program plan Edge receipt parent terminal (count + 1)

namespace Trace
variable {Edge : Config E → Config E → Prop} {receipt : Refusal E}
  {root terminal : Config E} {count : Nat}

theorem root_refused (trace : Trace G program plan Edge receipt root terminal count) :
    root.Refused G program plan receipt := by
  cases trace with
  | leaf created => exact created.refused
  | step parentRefused _ _ _ _ => exact parentRefused

theorem terminal_leaf (trace : Trace G program plan Edge receipt root terminal count) :
    Leaf G program plan terminal receipt := by
  induction trace with
  | leaf created => exact created
  | step _ _ _ _ _ ih => exact ih

theorem fuel_count (trace : Trace G program plan Edge receipt root terminal count) :
    terminal.fuel + count = root.fuel := by
  induction trace with
  | leaf _ => omega
  | step _ _ _ fuel _ ih => omega

theorem terminal_positive (trace : Trace G program plan Edge receipt root terminal count) :
    0 < terminal.fuel :=
  Config.refused_positive G program plan terminal receipt trace.terminal_leaf.refused

/-- A trace cannot relabel a refusal returned at its root. -/
theorem receipt_unique (trace : Trace G program plan Edge receipt root terminal count)
    {other : Refusal E} (refused : root.Refused G program plan other) : receipt = other := by
  have same := trace.root_refused
  unfold Config.Refused at same refused
  rw [same] at refused
  exact Halt.refused.inj (Except.error.inj refused)

/-- In particular, fuel cannot be skipped or consumed past the leaf. -/
theorem count_lt_fuel (trace : Trace G program plan Edge receipt root terminal count) :
    count < root.fuel := by
  have := trace.fuel_count
  have := trace.terminal_positive
  omega

end Trace

/-- Reusable inversion contract. Each child is reached by the supplied typed
edge at predecessor fuel and actually refuses the original receipt. -/
def OneStep (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (Edge : Config E → Config E → Prop) : Prop :=
  ∀ root receipt, root.Refused G program plan receipt →
    Leaf G program plan root receipt ∨
    ∃ child, Edge root child ∧ child.fuel + 1 = root.fuel ∧
      child.Refused G program plan receipt

/-- Fuel induction composes any discharged one-step interface. It does not
construct the aggregate edge union or prove the interface for all operations. -/
theorem trace_complete {Edge : Config E → Config E → Prop}
    (invert : OneStep G program plan Edge) (root : Config E) (receipt : Refusal E)
    (refused : root.Refused G program plan receipt) :
    ∃ terminal count, Trace G program plan Edge receipt root terminal count := by
  generalize fuelEq : root.fuel = fuel
  induction fuel using Nat.strongRecOn generalizing root with
  | ind fuel ih =>
    rcases invert root receipt refused with created | ⟨child, edge, pred, childRefused⟩
    · exact ⟨root, 0, .leaf created⟩
    · have smaller : child.fuel < fuel := by omega
      obtain ⟨terminal, count, rest⟩ := ih child.fuel smaller child childRefused rfl
      exact ⟨terminal, count + 1, .step refused childRefused edge pred rest⟩

end Solidity.Source.AssumptionV2.Traversal
