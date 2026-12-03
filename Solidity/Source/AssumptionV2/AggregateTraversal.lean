import Solidity.Source.AssumptionV2.TraceClosure
import Solidity.Source.AssumptionV2.Stability
import Solidity.Source.AssumptionV2.ExpressionTraversal
import Solidity.Source.AssumptionV2.StatementTraversal
import Solidity.Source.AssumptionV2.ModifierTraversal
import Solidity.Source.AssumptionV2.LoopTraversal
import Solidity.Source.AssumptionV2.Traversal
import Solidity.Source.AssumptionV2.DispatchTraversal

namespace Solidity.Source.AssumptionV2.Traversal

/-- The concrete union of edges from the existing typed Source invocation
    rules. Every edge retains the actual evaluated child and its context. -/
inductive AggregateEdge {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : Config E → Config E → Prop where
  | expression {parent child} : ExpressionEdge G program plan parent child → AggregateEdge G program plan parent child
  | pair {parent child} : PairEdge G program plan parent child → AggregateEdge G program plan parent child
  | args {parent child} : ArgsEdge G program plan parent child → AggregateEdge G program plan parent child
  | converted {parent child} : ConvertedEdge G program plan parent child → AggregateEdge G program plan parent child
  | reversed {parent child} : ReversedEdge G program plan parent child → AggregateEdge G program plan parent child
  | location {parent child} : LocationEdge G program plan parent child → AggregateEdge G program plan parent child
  | builtin {parent child} : BuiltinEdge G program plan parent child → AggregateEdge G program plan parent child
  | pay {parent child} : PaymentEdge G program plan parent child → AggregateEdge G program plan parent child
  | statement {parent child} : StatementEdge G program plan parent child → AggregateEdge G program plan parent child
  | items {parent child} : ItemsEdge G program plan parent child → AggregateEdge G program plan parent child
  | loop {parent child} : LoopEdge G program plan parent child → AggregateEdge G program plan parent child
  | modifiers {parent child} : ModifierEdge G program plan parent child → AggregateEdge G program plan parent child
  | internal {parent child} : InternalEdge G program plan parent child → AggregateEdge G program plan parent child
  | library {parent child} : LibraryEdge G program plan parent child → AggregateEdge G program plan parent child
  | address {parent child} : AddressEdge G program plan parent child → AggregateEdge G program plan parent child
  | entry {parent child} : EntryEdge G program plan parent child → AggregateEdge G program plan parent child
  | environment {parent child} : EnvironmentEdge G program plan parent child → AggregateEdge G program plan parent child
  | dispatch {parent child} : DispatchEdge G program parent child → AggregateEdge G program plan parent child

/-- An actual refusal is either created by the current assume or reached
    through a typed child that refuses the same receipt at predecessor fuel. -/
theorem aggregate_oneStep {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) : OneStep G program plan (AggregateEdge G program plan) := by
  intro root receipt refused
  have positive := root.refused_positive G program plan receipt refused
  rcases root with ⟨ctx, resultType, invocation, fuel, before⟩
  cases fuel with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ n =>
    cases invocation with
    | expression F known path calls e =>
      obtain ⟨child, edge, fuel, childRefused⟩ :=
        expression_origin G program plan n F known path calls e before receipt refused
      exact .inr ⟨child, .expression edge, ExpressionEdge.fuel edge, childRefused⟩
    | pair F known path calls a b =>
      obtain ⟨child, edge, childRefused⟩ :=
        pair_origin G program plan n F known path calls a b before receipt refused
      exact .inr ⟨child, .pair edge, PairEdge.fuel edge, childRefused⟩
    | args F known path calls es =>
      obtain ⟨child, edge, childRefused⟩ :=
        args_origin G program plan n F known path calls es before receipt refused
      exact .inr ⟨child, .args edge, ArgsEdge.fuel edge, childRefused⟩
    | converted F known path calls es =>
      obtain ⟨child, edge, childRefused⟩ :=
        converted_origin G program plan n F known path calls es before receipt refused
      exact .inr ⟨child, .converted edge, ConvertedEdge.fuel edge, childRefused⟩
    | reversed F known path calls es =>
      obtain ⟨child, edge, childRefused⟩ :=
        reversed_origin G program plan n F known path calls es before receipt refused
      exact .inr ⟨child, .reversed edge, ReversedEdge.fuel edge, childRefused⟩
    | location F known path calls l =>
      obtain ⟨child, edge, childRefused⟩ :=
        location_origin G program plan n F known path calls l before receipt refused
      exact .inr ⟨child, .location edge, LocationEdge.fuel edge, childRefused⟩
    | builtin F known path calls b args ty =>
      obtain ⟨child, edge, childRefused⟩ :=
        builtin_origin G program plan n F known path calls b args ty before receipt refused
      exact .inr ⟨child, .builtin edge, BuiltinEdge.fuel edge, childRefused⟩
    | pay F known path calls a value =>
      obtain ⟨child, edge, childRefused⟩ :=
        payment_origin G program plan n F known path calls a value before receipt refused
      exact .inr ⟨child, .pay edge, PaymentEdge.fuel edge, childRefused⟩
    | statement F known path calls nps ph s locals =>
      rcases statement_origin G program plan n F known path calls nps ph s locals before receipt refused with
        created | ⟨child, edge, childRefused⟩
      · exact .inl created
      · exact .inr ⟨child, .statement edge, StatementEdge.fuel edge, childRefused⟩
    | items F known path calls nps ph s locals =>
      rcases items_origin G program plan n F known path calls nps ph s locals before receipt refused with
        created | ⟨child, edge, childRefused⟩
      · exact .inl created
      · exact .inr ⟨child, .items edge, ItemsEdge.fuel edge, childRefused⟩
    | loop F known path calls nps ph cond post body locals =>
      obtain ⟨child, edge, childRefused⟩ :=
        loop_origin G program plan n F known path calls nps ph cond post body locals before receipt refused
      exact .inr ⟨child, .loop edge, LoopEdge.fuel edge, childRefused⟩
    | modifiers F known body decorated mods locals bodyPath modsPath calls =>
      obtain ⟨child, edge, fuel, childRefused⟩ :=
        modifiers_origin G program plan n F known body decorated mods locals bodyPath modsPath calls before receipt refused
      exact .inr ⟨child, .modifiers edge, (ModifierEdge.fuel edge).symm, childRefused⟩
    | internal F known path calls d values rs =>
      obtain ⟨child, edge, childRefused⟩ :=
        internal_origin G program plan n F known path calls d values rs before receipt refused
      exact .inr ⟨child, .internal edge, InternalEdge.fuel edge, childRefused⟩
    | library F path calls d values rs =>
      obtain ⟨child, edge, childRefused⟩ :=
        library_origin G program plan n F path calls d values rs before receipt refused
      exact .inr ⟨child, .library edge, LibraryEdge.fuel edge, childRefused⟩
    | address F path calls a value input static =>
      obtain ⟨child, edge, childRefused⟩ :=
        address_call_origin G program plan n F path calls a value input static before receipt refused
      exact .inr ⟨child, .address edge, AddressEdge.fuel edge, childRefused⟩
    | entry path calls a sender value input static c depth saved =>
      obtain ⟨child, edge, childRefused⟩ :=
        entry_origin G program plan n path calls a sender value input static c depth saved before receipt refused
      exact .inr ⟨child, .entry edge, EntryEdge.fuel edge, childRefused⟩
    | environment path calls depth static =>
      obtain ⟨child, edge, childRefused⟩ :=
        environment_origin G program plan n path calls depth static before receipt refused
      exact .inr ⟨child, .environment edge, EnvironmentEdge.fuel edge, childRefused⟩
    | dispatch F path calls input =>
      obtain ⟨child, edge, childRefused⟩ :=
        dispatch_origin G program plan n F path calls input before receipt refused
      exact .inr ⟨child, .dispatch edge, DispatchEdge.fuel edge, childRefused⟩

/-- A real recursive Source refusal has a finite trace to its creation site.
    The root and each visited child return the exact same refusal receipt. -/
theorem aggregate_trace_complete {E : Env} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (root : Config E) (receipt : Refusal E)
    (refused : root.Refused G program plan receipt) :
    ∃ terminal count, Trace G program plan (AggregateEdge G program plan) receipt root terminal count :=
  trace_complete (aggregate_oneStep G program plan) root receipt refused


private theorem invocation_below {E Γ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (invocation : Invocation E Γ α) {n m : Nat}
    (more : n ≤ m) : Below (invocation.run G program plan n) (invocation.run G program plan m) := by
  apply Below.mono (family := fun fuel => invocation.run G program plan fuel) _ more
  intro fuel
  have stable := family_succ G program plan fuel
  cases invocation with
  | expression F known path calls e => exact stable.expression F known path calls e
  | pair F known path calls a b => exact stable.pair F known path calls a b
  | args F known path calls es => exact stable.args F known path calls es
  | converted F known path calls es => exact stable.converted F known path calls es
  | reversed F known path calls es => exact stable.reversed F known path calls es
  | location F known path calls l => exact stable.location F known path calls l
  | builtin F known path calls b args τ => exact stable.builtin F known path calls b args τ
  | pay F known path calls a value => exact stable.pay F known path calls a value
  | statement F known path calls nps ph s locals =>
    exact stable.statement F known path calls nps ph s locals
  | items F known path calls nps ph items locals => exact stable.items F known path calls nps ph items locals
  | loop F known path calls nps ph cond post body locals =>
    exact stable.loop F known path calls nps ph cond post body locals
  | modifiers F known body decorated mods locals bodyPath modsPath calls =>
    exact stable.modifiers F known body decorated mods locals bodyPath modsPath calls
  | internal F known path calls d values rs => exact stable.internal F known path calls d values rs
  | library F path calls d values rs => exact stable.library F path calls d values rs
  | address F path calls a value input static => exact stable.address F path calls a value input static
  | entry path calls a sender value input static c depth saved =>
    exact stable.entry path calls a sender value input static c depth saved
  | environment path calls depth static => exact stable.environment path calls depth static
  | dispatch F path calls input => exact stable.dispatch F path calls input

/-- A refusal in the actual recursive family has a first horizon and a typed
trace at that horizon. Every earlier result times out. Every later result keeps
the entire returned state and refusal receipt, including the events. -/
theorem aggregate_refusal_first {E Γ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (invocation : Invocation E Γ α) (before : State E Γ)
    (n : Nat) (receipt : Refusal E) (refused : (Config.of n invocation before).Refused G program plan receipt) :
    ∃ first terminal count, first ≤ n ∧
      Trace G program plan (AggregateEdge G program plan) receipt (Config.of first invocation before) terminal count ∧
      (∀ k < first, ((invocation.run G program plan k).run before).1 = .error (.source .timeout)) ∧
      (∀ m, first ≤ m → (invocation.run G program plan m).run before =
        (invocation.run G program plan n).run before) := by
  let run := fun fuel => (invocation.run G program plan fuel).run before
  have stable {i j : Nat} (more : i ≤ j) : (run i).1 = .error (.source .timeout) ∨ run i = run j :=
    invocation_below G program plan invocation more before
  have earliest (horizon : Nat) (hit : (run horizon).1 = .error (.refused receipt)) :
      ∃ first ≤ horizon, (run first).1 = .error (.refused receipt) ∧
        ∀ k < first, (run k).1 = .error (.source .timeout) := by
    induction horizon with
    | zero => exact ⟨0, Nat.le_refl _, hit, fun k lt => (Nat.not_lt_zero k lt).elim⟩
    | succ horizon ih =>
      rcases stable (Nat.le_succ horizon) with timeout | same
      · refine ⟨horizon + 1, Nat.le_refl _, hit, ?_⟩
        intro k lt
        rcases stable (Nat.le_of_lt_succ lt) with earlier | eq
        · exact earlier
        · rw [eq]; exact timeout
      · obtain ⟨first, le, found, earlier⟩ := ih ((congrArg Prod.fst same).trans hit)
        exact ⟨first, Nat.le.step le, found, earlier⟩
  obtain ⟨first, le, found, earlier⟩ := earliest n refused
  obtain ⟨terminal, count, trace⟩ :=
    aggregate_trace_complete G program plan (Config.of first invocation before) receipt found
  have unchanged {m} (later : first ≤ m) : run first = run m := by
    rcases stable later with timeout | same
    · rw [found] at timeout
      cases timeout
    · exact same
  exact ⟨first, terminal, count, le, trace, earlier, fun _ later =>
    (unchanged later).symm.trans (unchanged le)⟩

end Solidity.Source.AssumptionV2.Traversal
