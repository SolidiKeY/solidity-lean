import Solidity.Source.AssumptionV2.TraceClosure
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

end Solidity.Source.AssumptionV2.Traversal
