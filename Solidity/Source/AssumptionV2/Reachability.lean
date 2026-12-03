import Solidity.Source.AssumptionV2.ExpressionTraversal
import Solidity.Source.AssumptionV2.DispatchTraversal
import Solidity.Source.AssumptionV2.ModifierTraversal
import Solidity.Source.AssumptionV2.LoopTraversal
import Solidity.Source.AssumptionV2.StatementTraversal

/-! Concrete aggregate edges retain the existing local execution witnesses.
The original partial Edge and Origin exports are retained. CompleteEdge below
consumes all landed operation-family exports for exhaustive extraction; no
completeness hypothesis is imposed on programs. -/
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

/-- A consumer with exhaustive local extraction gets a bounded concrete origin.
The extraction hypothesis is explicit here; discharging it for the complete
Source family remains the aggregate implementation obligation. -/
example {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (receipt : Refusal E)
    (decompose : ∀ root, root.Refused G program plan receipt →
      Leaf G program plan root receipt ∨
        ∃ child, Edge G program plan root child ∧ child.Refused G program plan receipt)
    (root : Config E) (refused : root.Refused G program plan receipt) :
    ∃ count terminal, count < root.fuel ∧ count + terminal.fuel = root.fuel ∧
      RefusalPath G program plan (Edge G program plan) receipt count root terminal ∧
      Leaf G program plan terminal receipt := by
  have origin : Origin G program plan root receipt :=
    finite_refusal_descent G program plan _ receipt Edge.fuel decompose root refused
  exact origin.bounded

/-- A path prefix can be joined to a known creation path without changing its
receipt or losing the selected runtime edges. -/
example {E} {G : Glob E} {program : Program G.prog} {plan} {receipt : Refusal E}
    {root middle : Config E} {count}
    (initialPath : RefusalPath G program plan (Edge G program plan) receipt count root middle)
    (suffix : Origin G program plan middle receipt) : Origin G program plan root receipt := by
  obtain ⟨more, terminal, rest, leaf⟩ := suffix
  exact ⟨count + more, terminal, initialPath.append rest, leaf⟩

/-- Actual mutation before assumption checking produces a concrete aggregate
origin; its root refusal and bounded terminal visit use the same receipt. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let first : Stmt E [] false .body [.bool] [.bool] := .legacy (.expr (.assign (.local .here) (.bool false)))
    let guard : Guard E [.bool] := ⟨"after-assignment", .local .here⟩
    let rest : Items E [] false .body [.bool] [.bool] := .assume guard .nil
    let root := Config.of 9 (.items F true [] [] 0 none (.stmt first rest) (.cons (.bool true) .nil)) (.nil, state)
    let receipt : Refusal E := ⟨[.bool], point G none F true 0 none [1] []
      (.items guard (.nil : Items E [] false .body [.bool] [.bool])),
      (.cons (.bool false) .nil, state), (.cons (.bool false) .nil, state)⟩
    Origin G (Program.legacy G.prog) none root receipt ∧ root.Refused G (Program.legacy G.prog) none receipt := by
  have selected := Traversal.Examples.mutation_then_leaf G F state
  have origin := Origin.prepend (by rfl) (.items selected.1) (Origin.of_leaf selected.2)
  exact ⟨origin, origin.refused⟩

/-- Aggregate item descent retains arbitrary continuations and exact receipt. -/
example {E R M k Γ Δ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (items : Items E R M k Γ Δ) locals before receipt
    (refused : (Config.of (n+1) (.items F known path calls nps ph items locals) before).Refused G program plan receipt) :
    Origin G program plan (Config.of (n+1) (.items F known path calls nps ph items locals) before) receipt ∨
    ∃ child, Edge G program plan (Config.of (n+1) (.items F known path calls nps ph items locals) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  rcases items_step G program plan n F known path calls nps ph items locals before receipt refused with
    leaf | ⟨child, selected, reached⟩
  · exact .inl (.of_leaf leaf)
  · have fuel := selected.fuel
    exact .inr ⟨child, selected, by change child.fuel + 1 = n + 1 at fuel; omega, reached⟩

/-- Modifier execution selects a strictly smaller actually refusing child. -/
example {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known) (b : RBody E) (decorated : Body b) mods locals bodyPath modsPath calls before receipt
    (refused : (Config.of (n+1) (.modifiers F known b decorated mods locals bodyPath modsPath calls)
      before).Refused G program plan receipt) :
    ∃ child, Edge G program plan
      (Config.of (n+1) (.modifiers F known b decorated mods locals bodyPath modsPath calls) before) child ∧
      child.fuel < n+1 ∧ child.Refused G program plan receipt := by
  obtain ⟨child, selected, fuel, reached⟩ :=
    modifiers_step G program plan n F known b decorated mods locals bodyPath modsPath calls before receipt refused
  exact ⟨child, selected, by omega, reached⟩

/-- Additive completion of the original aggregate relation. Every edge retains
its checked local execution/lookup/entry evidence, including dispatch. -/
inductive CompleteEdge {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : Config E → Config E → Prop where
  | prior {parent child} : Edge G program plan parent child → CompleteEdge G program plan parent child
  | expression {parent child} : ExpressionEdge G program plan parent child → CompleteEdge G program plan parent child
  | dispatch {parent child} : DispatchEdge G program parent child → CompleteEdge G program plan parent child

theorem CompleteEdge.fuel {E G program plan} {parent child : Config E}
    (edge : CompleteEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge with
  | prior selected => exact selected.fuel
  | expression selected => exact selected.fuel
  | dispatch selected => exact selected.fuel

/-- Exhaustive actual-family extraction over all eighteen operations. There is
no callback-stability, termination, continuation or admission hypothesis. -/
theorem decompose {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (root : Config E) (receipt : Refusal E)
    (refused : root.Refused G program plan receipt) :
    Leaf G program plan root receipt ∨
      ∃ child, CompleteEdge G program plan root child ∧ child.Refused G program plan receipt := by
  have positive := Config.refused_positive G program plan root receipt refused
  rcases root with ⟨Γ, α, invocation, n, before⟩
  cases n with
  | zero => change 0 < 0 at positive; omega
  | succ n =>
    cases invocation with
    | expression F known path calls e =>
      obtain ⟨child, selected, _, reached⟩ := expression_origin G program plan n F known path calls e before receipt refused
      exact .inr ⟨child, .expression selected, reached⟩
    | pair F known path calls a b =>
      obtain ⟨child, selected, reached⟩ := pair_origin G program plan n F known path calls a b before receipt refused
      exact .inr ⟨child, .prior (.pair selected), reached⟩
    | args F known path calls es =>
      obtain ⟨child, selected, reached⟩ := args_origin G program plan n F known path calls es before receipt refused
      exact .inr ⟨child, .prior (.args selected), reached⟩
    | converted F known path calls es =>
      obtain ⟨child, selected, reached⟩ := converted_origin G program plan n F known path calls es before receipt refused
      exact .inr ⟨child, .prior (.converted selected), reached⟩
    | reversed F known path calls es =>
      obtain ⟨child, selected, reached⟩ := reversed_origin G program plan n F known path calls es before receipt refused
      exact .inr ⟨child, .prior (.reversed selected), reached⟩
    | location F known path calls loc =>
      obtain ⟨child, selected, reached⟩ := location_origin G program plan n F known path calls loc before receipt refused
      exact .inr ⟨child, .prior (.location selected), reached⟩
    | builtin F known path calls b es ty =>
      obtain ⟨child, selected, reached⟩ := builtin_origin G program plan n F known path calls b es ty before receipt refused
      exact .inr ⟨child, .prior (.builtin selected), reached⟩
    | pay F known path calls a value =>
      obtain ⟨child, selected, reached⟩ := payment_origin G program plan n F known path calls a value before receipt refused
      exact .inr ⟨child, .prior (.payment selected), reached⟩
    | items F known path calls nps ph items locals =>
      rcases items_origin G program plan n F known path calls nps ph items locals before receipt refused with leaf | ⟨child, selected, reached⟩
      · exact .inl leaf
      · exact .inr ⟨child, .prior (.items selected), reached⟩
    | statement F known path calls nps ph stmt locals =>
      rcases statement_origin G program plan n F known path calls nps ph stmt locals before receipt refused with leaf | ⟨child, selected, reached⟩
      · exact .inl leaf
      · exact .inr ⟨child, .prior (.statement selected), reached⟩
    | loop F known path calls nps ph cond post body locals =>
      obtain ⟨child, selected, reached⟩ := loop_origin G program plan n F known path calls nps ph cond post body locals before receipt refused
      exact .inr ⟨child, .prior (.loop selected), reached⟩
    | modifiers F known b decorated mods locals bodyPath modsPath calls =>
      obtain ⟨child, selected, _, reached⟩ := modifiers_origin G program plan n F known b decorated mods locals bodyPath modsPath calls before receipt refused
      exact .inr ⟨child, .prior (.modifier selected), reached⟩
    | internal F known path calls d values rs =>
      obtain ⟨child, selected, reached⟩ := internal_origin G program plan n F known path calls d values rs before receipt refused
      exact .inr ⟨child, .prior (.internal selected), reached⟩
    | library F path calls d values rs =>
      obtain ⟨child, selected, reached⟩ := library_origin G program plan n F path calls d values rs before receipt refused
      exact .inr ⟨child, .prior (.library selected), reached⟩
    | address F path calls addr value input static =>
      obtain ⟨child, selected, reached⟩ := address_call_origin G program plan n F path calls addr value input static before receipt refused
      exact .inr ⟨child, .prior (.address selected), reached⟩
    | entry path calls addr sender value input static contract depth saved =>
      obtain ⟨child, selected, reached⟩ := entry_origin G program plan n path calls addr sender value input static contract depth saved before receipt refused
      exact .inr ⟨child, .prior (.entry selected), reached⟩
    | environment path calls depth static =>
      obtain ⟨child, selected, reached⟩ := environment_origin G program plan n path calls depth static before receipt refused
      exact .inr ⟨child, .prior (.environment selected), reached⟩
    | dispatch F path calls input =>
      obtain ⟨child, selected, reached⟩ := dispatch_origin G program plan n F path calls input before receipt refused
      exact .inr ⟨child, .dispatch selected, reached⟩

/-- Every actual refusal has a finite concrete path to its actual typed guard
creation, with the identical receipt and exact terminal post-state. All Source
inputs, plans and arbitrary initial continuations remain in the domain. -/
theorem reached {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (root : Config E) (receipt : Refusal E)
    (refused : root.Refused G program plan receipt) :
    ∃ count terminal, RefusalPath G program plan (CompleteEdge G program plan) receipt count root terminal ∧
      Leaf G program plan terminal receipt ∧ count < root.fuel ∧
      count + terminal.fuel = root.fuel ∧
      terminal.run G program plan = (.error (.refused receipt), (terminal.before.1, receipt.after.2)) := by
  obtain ⟨count, terminal, path, leaf⟩ := finite_refusal_descent G program plan _ receipt
    CompleteEdge.fuel (fun node reached => decompose G program plan node receipt reached) root refused
  exact ⟨count, terminal, path, leaf, path.length_lt CompleteEdge.fuel,
    path.fuel CompleteEdge.fuel, leaf.run_eq⟩

/-- Full-input item entry consumes exhaustive extraction, including arbitrary
retained initial continuations; callers provide only an actual refusal. -/
example {E R M k Γ Δ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls nps ph) (items : Items E R M k Γ Δ) locals before receipt
    (refused : (Config.of n (.items F known path calls nps ph items locals) before).Refused G program plan receipt) :
    ∃ count terminal, RefusalPath G program plan (CompleteEdge G program plan) receipt count
      (Config.of n (.items F known path calls nps ph items locals) before) terminal ∧
      Leaf G program plan terminal receipt ∧ count < n := by
  obtain ⟨count, terminal, visited, leaf, bound, _⟩ := reached G program plan _ receipt refused
  exact ⟨count, terminal, visited, leaf, bound⟩

end Solidity.Source.AssumptionV2.Reachability
