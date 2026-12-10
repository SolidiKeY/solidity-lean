import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceipt

/-! Edge-only closure is conditional on the concrete single-edge transport law. No
ancestor refusal is stored in the path, and no ancestor post-state is identified
with the terminal post-state. Concrete propagation is supplied by the caller. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure

open Source.AssumptionV2 Source.AssumptionV2.Traversal

/-- A length-indexed, universe-polymorphic path containing only selected edges. -/
inductive Path {α : Sort u} (edge : α → α → Prop) : Nat → α → α → Prop where
  | nil (root : α) : Path edge 0 root root
  | cons {n root child terminal} (selected : edge root child)
      (later : Path edge n child terminal) : Path edge (n + 1) root terminal

section
variable {E : Source.Env} {G : Source.Glob E} {program : Program G.prog}
  {plan : Source.FailureExecution.RuntimePlan}

/-- The sole operational hypothesis: each actual selected edge transports the
identical refusal receipt from its child to its parent. -/
def SingleEdgeTransport (G : Source.Glob E) (program : Program G.prog)
    (plan : Source.FailureExecution.RuntimePlan) : Prop :=
  ∀ {parent child : Config E} {receipt : Refusal E},
    AggregateEdge G program plan parent child →
    child.Refused G program plan receipt → parent.Refused G program plan receipt

/-- Every actual edge consumes exactly one unit of fuel, also at length zero. -/
theorem Path.fuel {n : Nat} {root terminal : Config E}
    (path : Path (AggregateEdge G program plan) n root terminal) :
    n + terminal.fuel = root.fuel := by
  induction path with
  | nil => exact Nat.zero_add _
  | cons selected later ih =>
    have step := Reachability.CompleteEdge.fuel selected
    omega

/-- Closure uses only the named single-edge transport law and the terminal leaf. -/
theorem refused (singleEdgeTransport : SingleEdgeTransport G program plan)
    {n : Nat} {root terminal : Config E} {receipt : Refusal E}
    (path : Path (AggregateEdge G program plan) n root terminal)
    (leaf : Leaf G program plan terminal receipt) : root.Refused G program plan receipt := by
  induction path with
  | nil => exact leaf.refused
  | cons selected later ih => exact singleEdgeTransport selected (ih leaf)

/-- Package the exact creating invocation, guard evaluation and terminal run.
The fuel bounds follow from the edges and positive leaf fuel, not premises. -/
theorem exact_receipt (singleEdgeTransport : SingleEdgeTransport G program plan)
    {n : Nat} {root terminal : Config E} {receipt : Refusal E}
    (path : Path (AggregateEdge G program plan) n root terminal)
    (leaf : Leaf G program plan terminal receipt) :
    root.Refused G program plan receipt ∧ n + terminal.fuel = root.fuel ∧ n < root.fuel ∧
    ∃ fuel, terminal.fuel = fuel + 1 ∧
      RecursiveReceipt.creation G plan terminal = some ⟨receipt.ctx, receipt.point, receipt.before⟩ ∧
      (RecursiveReceipt.origin terminal = .item ∨ RecursiveReceipt.origin terminal = .statement) ∧
      RecursiveReceipt.calls terminal = receipt.point.calls ∧ receipt.point.global = G ∧
      receipt.point.plan = plan ∧ receipt.before.2 = terminal.before.2 ∧
      (((family G program plan fuel).blockCalls receipt.point.calldataKnown).boolean
        receipt.point.frame (receipt.point.path ++ [0]) receipt.point.calls
        receipt.point.site.guard.expression).run receipt.before = (.ok false, receipt.after) ∧
      terminal.run G program plan = (.error (.refused receipt), (terminal.before.1, receipt.after.2)) := by
  have exactLeaf := RecursiveReceipt.leaf_exact leaf
  have fuel := path.fuel
  have positive : 0 < terminal.fuel := by
    obtain ⟨pred, eq, _⟩ := exactLeaf
    omega
  exact ⟨refused singleEdgeTransport path leaf, fuel, by omega, exactLeaf⟩

end
end Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure
