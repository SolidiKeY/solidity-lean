import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

/-! Kernel controls over arbitrary typed configurations. These exercise endpoint
identity, one edge and two edges without assuming any ancestor refusal. -/
namespace Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure

open Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal
open Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure

variable {E : Source.Env} {G : Source.Glob E} {program : Program G.prog}
  {plan : Source.FailureExecution.RuntimePlan} {receipt : Refusal E}

/-- A creating invocation itself needs no concrete edge law at length zero. -/
theorem zero_edges {terminal : Config E} (leaf : Leaf G program plan terminal receipt) :
    Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure.Path (AggregateEdge G program plan) 0 terminal terminal ∧
    terminal.Refused G program plan receipt ∧ 0 + terminal.fuel = terminal.fuel ∧
    0 < terminal.fuel := by
  obtain ⟨pred, fuel, _⟩ :=
    Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceipt.leaf_exact leaf
  exact ⟨.nil terminal, leaf.refused, Nat.zero_add _, by omega⟩

/-- Construct an actual statement creation leaf from its guard evaluation,
retaining arbitrary typed context, continuation, frame, inputs and states. -/
theorem statement_creation {R M k Γ Δ} (n : Nat) (F : Source.Fr) (known : Bool)
    (sitePath : List Nat) (calls : List Source.Decl) (nps : Nat) (ph : Option (Continuation E))
    (guard : Guard E Γ) (next : Source.AssumptionV2.Stmt E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (before : Source.AssumptionV2.State E []) (after : Source.AssumptionV2.State E Γ)
    (evaluation : (((family G program plan n).blockCalls known).boolean F (sitePath ++ [0]) calls
      guard.expression).run (locals, before.2) = (.ok false, after)) :
    let terminal := Config.of (n + 1)
      (.statement F known sitePath calls nps ph (.assume guard next) locals) before
    let receipt : Refusal E :=
      ⟨Γ, point G plan F known nps ph sitePath calls (.statement guard next), (locals, before.2), after⟩
    terminal.Refused G program plan receipt ∧ 0 < terminal.fuel ∧
      terminal.run G program plan = (.error (.refused receipt), (terminal.before.1, receipt.after.2)) := by
  have leaf := Leaf.statement n F known sitePath calls nps ph guard next locals before after evaluation
  exact ⟨leaf.refused, Nat.zero_lt_succ _, leaf.run_eq⟩

/-- One actual edge transports the receipt and accounts for precisely one fuel. -/
theorem one_edge (transport : SingleEdgeTransport G program plan)
    {root terminal : Config E} (edge : AggregateEdge G program plan root terminal)
    (leaf : Leaf G program plan terminal receipt) :
    root.Refused G program plan receipt ∧ 1 + terminal.fuel = root.fuel ∧ 1 < root.fuel := by
  have result := exact_receipt transport (.cons edge (.nil terminal)) leaf
  exact ⟨result.1, result.2.1, result.2.2.1⟩

/-- Two selected edges preserve receipt identity; only the terminal's complete
run result is fixed, leaving ancestor local and world states unrestricted. -/
theorem two_edges (transport : SingleEdgeTransport G program plan)
    {root middle terminal : Config E} (first : AggregateEdge G program plan root middle)
    (second : AggregateEdge G program plan middle terminal)
    (leaf : Leaf G program plan terminal receipt) :
    root.Refused G program plan receipt ∧ 2 + terminal.fuel = root.fuel ∧ 2 < root.fuel ∧
    terminal.run G program plan = (.error (.refused receipt), (terminal.before.1, receipt.after.2)) := by
  have result := exact_receipt transport (.cons first (.cons second (.nil terminal))) leaf
  exact ⟨result.1, result.2.1, result.2.2.1, leaf.run_eq⟩

/-- The creating point and before-state are extracted from the same terminal
leaf after closure, without identifying any ancestor state with them. -/
theorem creation_identity (transport : SingleEdgeTransport G program plan)
    {n : Nat} {root terminal : Config E}
    (path : Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure.Path (AggregateEdge G program plan) n root terminal)
    (leaf : Leaf G program plan terminal receipt) :
    root.Refused G program plan receipt ∧
    Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceipt.creation G plan terminal =
      some ⟨receipt.ctx, receipt.point, receipt.before⟩ := by
  obtain ⟨rootRefused, _, _, pred, _, created, _⟩ := exact_receipt transport path leaf
  exact ⟨rootRefused, created⟩

#print axioms Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure.Path.fuel
#print axioms refused
#print axioms exact_receipt
#print axioms zero_edges
#print axioms statement_creation
#print axioms one_edge
#print axioms two_edges
#print axioms creation_identity

end Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure
