import Solidity.Source.AssumptionV2.ModifierTraversal
import Solidity.Source.AssumptionV2.LoopTraversal
import Solidity.Source.AssumptionV2.StatementTraversal

/-! Concrete aggregate edges retain the existing local execution witnesses.
This module does not yet prove exhaustive extraction for every invocation.
Expression, dispatch and complete statement extraction remain with their
operation-family owners; no completeness hypothesis is imposed on programs. -/
namespace Solidity.Source.AssumptionV2.Reachability
open Solidity.Roadmap Traversal

/-- The selected Source child carries its original typed local edge evidence.
In particular runtime lookup, entry and state-prefix witnesses are not erased. -/
inductive Edge {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : Config E → Config E → Prop where
  | items {parent child} (selected : ItemsEdge G program plan parent child) : Edge G program plan parent child
  | pair {parent child} (selected : PairEdge G program plan parent child) : Edge G program plan parent child
  | args {parent child} (selected : ArgsEdge G program plan parent child) : Edge G program plan parent child
  | reversed {parent child} (selected : ReversedEdge G program plan parent child) : Edge G program plan parent child
  | converted {parent child} (selected : ConvertedEdge G program plan parent child) : Edge G program plan parent child
  | builtin {parent child} (selected : BuiltinEdge G program plan parent child) : Edge G program plan parent child
  | payment {parent child} (selected : PaymentEdge G program plan parent child) : Edge G program plan parent child
  | internal {parent child} (selected : InternalEdge G program plan parent child) : Edge G program plan parent child
  | library {parent child} (selected : LibraryEdge G program plan parent child) : Edge G program plan parent child
  | entry {parent child} (selected : EntryEdge G program plan parent child) : Edge G program plan parent child
  | location {parent child} (selected : LocationEdge G program plan parent child) : Edge G program plan parent child
  | address {parent child} (selected : AddressEdge G program plan parent child) : Edge G program plan parent child
  | environment {parent child} (selected : EnvironmentEdge G program plan parent child) : Edge G program plan parent child
  | loop {parent child} (selected : LoopEdge G program plan parent child) : Edge G program plan parent child
  | modifier {parent child} (selected : ModifierEdge G program plan parent child) : Edge G program plan parent child
  | statement {parent child} (selected : StatementEdge G program plan parent child) : Edge G program plan parent child

/-- Aggregate edges consume one actual predecessor call, with no adapter fuel. -/
theorem Edge.fuel {E G program plan} {parent child : Config E}
    (edge : Edge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge with
  | items selected => exact selected.fuel
  | pair selected => exact selected.fuel
  | args selected => exact selected.fuel
  | reversed selected => exact selected.fuel
  | converted selected => exact selected.fuel
  | builtin selected => exact selected.fuel
  | payment selected => exact selected.fuel
  | internal selected => exact selected.fuel
  | library selected => exact selected.fuel
  | entry selected => exact selected.fuel
  | location selected => exact selected.fuel
  | address selected => exact selected.fuel
  | environment selected => exact selected.fuel
  | loop selected => exact selected.fuel
  | modifier selected => exact selected.fuel.symm
  | statement selected => exact selected.fuel

/-- A concrete root-to-site witness retains one receipt at every actual visit. -/
def Origin {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (root : Config E) (receipt : Refusal E) : Prop :=
  ∃ count terminal, RefusalPath G program plan (Edge G program plan) receipt count root terminal ∧
    Leaf G program plan terminal receipt

namespace Origin
variable {E} {G : Glob E} {program : Program G.prog} {plan}
  {root child : Config E} {receipt : Refusal E}

theorem of_leaf (leaf : Leaf G program plan root receipt) : Origin G program plan root receipt :=
  ⟨0, root, .nil root leaf.refused, leaf⟩

theorem prepend (refused : root.Refused G program plan receipt)
    (selected : Edge G program plan root child) (origin : Origin G program plan child receipt) :
    Origin G program plan root receipt := by
  obtain ⟨count, terminal, path, leaf⟩ := origin
  exact ⟨count+1, terminal, .cons refused selected path, leaf⟩

theorem refused (origin : Origin G program plan root receipt) : root.Refused G program plan receipt := by
  obtain ⟨_, _, path, _⟩ := origin
  exact path.root_refused

theorem bounded (origin : Origin G program plan root receipt) :
    ∃ count terminal, count < root.fuel ∧ count + terminal.fuel = root.fuel ∧
      RefusalPath G program plan (Edge G program plan) receipt count root terminal ∧
      Leaf G program plan terminal receipt := by
  obtain ⟨count, terminal, path, leaf⟩ := origin
  exact ⟨count, terminal, path.length_lt Edge.fuel, path.fuel Edge.fuel, path, leaf⟩
end Origin

/-- Complete local item extraction consumes the existing checked owner export,
including arbitrary retained continuations and actual guard-evaluation order. -/
theorem items_step {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known path calls nps ph) (items : Items E R M k Γ Δ)
    (locals : Locals E.layout Γ) (before : State E []) (receipt : Refusal E)
    (refused : (Config.of (n+1) (.items F known path calls nps ph items locals) before).Refused G program plan receipt) :
    Leaf G program plan (Config.of (n+1) (.items F known path calls nps ph items locals) before) receipt ∨
    ∃ child, Edge G program plan (Config.of (n+1) (.items F known path calls nps ph items locals) before) child ∧
      child.Refused G program plan receipt := by
  rcases items_origin G program plan n F known path calls nps ph items locals before receipt refused with
    leaf | ⟨child, selected, reached⟩
  · exact .inl leaf
  · exact .inr ⟨child, .items selected, reached⟩

/-- Modifier lookup and entry witnesses survive aggregate injection intact. -/
theorem modifiers_step {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n F known) (b : RBody E) (decorated : Body b)
    mods locals bodyPath modsPath calls before receipt
    (refused : (Config.of (n+1) (.modifiers F known b decorated mods locals bodyPath modsPath calls)
      before).Refused G program plan receipt) :
    ∃ child, Edge G program plan
      (Config.of (n+1) (.modifiers F known b decorated mods locals bodyPath modsPath calls) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, selected, fuel, reached⟩ :=
    modifiers_origin G program plan n F known b decorated mods locals bodyPath modsPath calls before receipt refused
  exact ⟨child, .modifier selected, fuel, reached⟩

end Solidity.Source.AssumptionV2.Reachability
