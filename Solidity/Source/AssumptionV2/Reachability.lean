import Solidity.Source.AssumptionV2.AggregateTraversal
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

/-- The complete relation reuses the checked aggregate union. -/
abbrev CompleteEdge {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) := AggregateEdge G program plan

theorem CompleteEdge.fuel {E G program plan} {parent child : Config E}
    (edge : CompleteEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rename_i selected <;> first
    | exact selected.fuel
    | exact selected.fuel.symm

/-- Exhaustive actual-family extraction over all eighteen operations. There is
no callback-stability, termination, continuation or admission hypothesis. -/
theorem decompose {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (root : Config E) (receipt : Refusal E)
    (refused : root.Refused G program plan receipt) :
    Leaf G program plan root receipt ∨
      ∃ child, CompleteEdge G program plan root child ∧ child.Refused G program plan receipt := by
  rcases aggregate_oneStep G program plan root receipt refused with leaf | ⟨child, edge, _, refused⟩
  · exact .inl leaf
  · exact .inr ⟨child, edge, refused⟩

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

/-! ## Owner handoff

The statements below are the scoped interface for the reference owner. They are
stated over every typed `Invocation` of the closed family, every runtime plan,
every calldata-knowledge flag and every starting state. None of them has a
termination, admission, callback or cleanliness premise on an annotated input.
The reference may read only the Source syntax, states and execution rules that
appear in these statements. -/

/-- Horizon stability for each of the eighteen operations. A shorter horizon
either timed out or already returned the complete later result and state. -/
theorem invocation_below {E Γ α} (G : Glob E) (program : Program G.prog)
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

/-- A result other than timeout is final. Every other horizon is either a
strictly smaller timeout or returns the same result and the same complete
state, so completion, revert, panic, stuck and refusal never change into one
another when the horizon changes. -/
theorem settled {E Γ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (invocation : Invocation E Γ α) (before : State E Γ)
    (n : Nat) (done : ((invocation.run G program plan n).run before).1 ≠ .error (.source .timeout))
    (m : Nat) :
    (m < n ∧ ((invocation.run G program plan m).run before).1 = .error (.source .timeout)) ∨
      (invocation.run G program plan m).run before = (invocation.run G program plan n).run before := by
  rcases Nat.le_total m n with le | le
  · rcases invocation_below G program plan invocation le before with timeout | same
    · refine .inl ⟨Nat.lt_of_le_of_ne le ?_, timeout⟩
      rintro rfl
      exact done timeout
    · exact .inr same
  · rcases invocation_below G program plan invocation le before with timeout | same
    · exact (done timeout).elim
    · exact .inr same.symm

/-- The execution times out at every horizon. -/
def Diverges {E Γ α} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (invocation : Invocation E Γ α) (before : State E Γ) : Prop :=
  ∀ n, ((invocation.run G program plan n).run before).1 = .error (.source .timeout)

/-- Source assumption refusal is separate from every other outcome. Once one
horizon refuses, each other horizon is a strictly smaller timeout or returns
the same receipt with the same complete state. -/
theorem refusal_separate {E Γ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (invocation : Invocation E Γ α) (before : State E Γ)
    (n : Nat) (receipt : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt) (m : Nat) :
    (m < n ∧ ((invocation.run G program plan m).run before).1 = .error (.source .timeout)) ∨
      (invocation.run G program plan m).run before = (invocation.run G program plan n).run before := by
  apply settled
  intro timeout
  have same : ((invocation.run G program plan n).run before).1 = .error (.refused receipt) := refused
  rw [same] at timeout
  cases timeout

/-- A refusing execution does not diverge. -/
theorem refusal_not_divergent {E Γ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (invocation : Invocation E Γ α) (before : State E Γ)
    (n : Nat) (receipt : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt) :
    ¬ Diverges G program plan invocation before := by
  intro diverges
  have same : ((invocation.run G program plan n).run before).1 = .error (.refused receipt) := refused
  rw [diverges n] at same
  cases same

/-- A refusing execution has no revert, panic or stuck result at any horizon.
The only ordinary failure it shows is the timeout of a strictly smaller one. -/
theorem refusal_not_ordinary {E Γ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (invocation : Invocation E Γ α) (before : State E Γ)
    (n : Nat) (receipt : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt) (m : Nat)
    (why : Solidity.Source.Halt)
    (failed : ((invocation.run G program plan m).run before).1 = .error (.source why)) :
    why = .timeout ∧ m < n := by
  have at_n : ((invocation.run G program plan n).run before).1 = .error (.refused receipt) := refused
  rcases refusal_separate G program plan invocation before n receipt refused m with ⟨lt, timeout⟩ | same
  · rw [failed] at timeout
    cases timeout
    exact ⟨rfl, lt⟩
  · rw [same, at_n] at failed
    cases failed

/-- A refusing execution has no normal result at any horizon. -/
theorem refusal_not_completed {E Γ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (invocation : Invocation E Γ α) (before : State E Γ)
    (n : Nat) (receipt : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt) (m : Nat) (value : α) :
    ((invocation.run G program plan m).run before).1 ≠ .ok value := by
  intro completed
  have at_n : ((invocation.run G program plan n).run before).1 = .error (.refused receipt) := refused
  rcases refusal_separate G program plan invocation before n receipt refused m with ⟨_, timeout⟩ | same
  · rw [completed] at timeout
    cases timeout
  · rw [same, at_n] at completed
    cases completed

/-- Two refusing horizons return one receipt. -/
theorem refusal_unique {E Γ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (invocation : Invocation E Γ α) (before : State E Γ)
    (n m : Nat) (receipt other : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt)
    (again : (Config.of m invocation before).Refused G program plan other) : other = receipt := by
  have at_n : ((invocation.run G program plan n).run before).1 = .error (.refused receipt) := refused
  have at_m : ((invocation.run G program plan m).run before).1 = .error (.refused other) := again
  rcases refusal_separate G program plan invocation before n receipt refused m with ⟨_, timeout⟩ | same
  · rw [at_m] at timeout
    cases timeout
  · rw [same, at_n] at at_m
    cases at_m
    rfl

/-- The refusal handoff. A refusal of any operation has a first refusing
horizon. At that horizon a finite path of actual typed child executions leads
to the `assume` whose guard evaluated to false, and each visit returns the same
receipt. The terminal visit is the item or statement `assume` that evaluated
the guard, with its own locals and global state; a guard in a loop body or a
callee is reached through the loop and call edges of the path. Smaller
horizons time out and larger ones keep the complete result and state. -/
theorem refusal_handoff {E Γ α} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (invocation : Invocation E Γ α) (before : State E Γ)
    (n : Nat) (receipt : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt) :
    ∃ first count terminal, first ≤ n ∧
      RefusalPath G program plan (CompleteEdge G program plan) receipt count
        (Config.of first invocation before) terminal ∧
      Leaf G program plan terminal receipt ∧ count < first ∧ count + terminal.fuel = first ∧
      terminal.run G program plan = (.error (.refused receipt), (terminal.before.1, receipt.after.2)) ∧
      (∀ k < first, ((invocation.run G program plan k).run before).1 = .error (.source .timeout)) ∧
      (∀ m, first ≤ m → (invocation.run G program plan m).run before =
        (invocation.run G program plan n).run before) := by
  obtain ⟨first, _, _, le, _, earlier, later⟩ :=
    aggregate_refusal_first G program plan invocation before n receipt refused
  have found : (Config.of first invocation before).Refused G program plan receipt := by
    change ((invocation.run G program plan first).run before).1 = _
    rw [later first (Nat.le_refl _)]
    exact refused
  obtain ⟨count, terminal, visited, leaf, bound, fuel, run⟩ :=
    reached G program plan (Config.of first invocation before) receipt found
  exact ⟨first, count, terminal, le, visited, leaf, bound, fuel, run, earlier, later⟩

/-! ### Erasure

An operation without an `assume` is a legacy operation. Its decorated run is
the injection of the original Source evaluator at the same horizon. -/

/-- No `assume` occurs in the syntax or the retained continuation of the
operation. The fourteen operations that carry only original Source syntax are
legacy operations unconditionally. -/
def Legacy {E Γ α} : Invocation E Γ α → Prop
  | .statement _ _ _ _ _ ph s _ => Continuation.UnannotatedOption ph ∧ s.Unannotated
  | .items _ _ _ _ _ ph s _ => Continuation.UnannotatedOption ph ∧ s.Unannotated
  | .loop _ _ _ _ _ ph _ _ body _ => Continuation.UnannotatedOption ph ∧ body.Unannotated
  | .modifiers _ _ _ decorated _ _ _ _ _ => decorated.Unannotated
  | _ => True

/-- The original Source evaluator call that the operation decorates. -/
def source {E Γ α} (G : Glob E) (plan : FailureExecution.RuntimePlan) (n : Nat) :
    Invocation E Γ α → Solidity.Source.EM E Γ α
  | .expression F known _ _ e => evalE G F n e plan known
  | .pair F known _ _ a b => evalPair G F n a b plan known
  | .args F known _ _ es => evalArgs G F n es plan known
  | .converted F known _ _ es => evalConvArgs G F n es plan known
  | .reversed F known _ _ es => evalArgsRev G F n es plan known
  | .location F known _ _ l => evalLoc G F n l plan known
  | .builtin F known _ _ b args τ => evalBuiltin G F n b args τ plan known
  | .pay F known _ _ a value => Solidity.Source.pay G F n a value plan known
  | .statement F known _ _ nps ph s locals =>
    execS G F n nps (ph.map Continuation.erase) s.erase locals plan known
  | .items F known _ _ nps ph s locals =>
    execItems G F n nps (ph.map Continuation.erase) s.erase locals plan known
  | .loop F known _ _ nps ph cond post body locals =>
    forIter G F n nps (ph.map Continuation.erase) cond post body.erase locals plan known
  | .modifiers F known b _ mods locals _ _ _ => runMods G F n b mods locals plan known
  | .internal F known _ _ d values rs => callInternal G F n d values rs plan known
  | .library F _ _ d values rs => callLibrary G F n d values rs plan
  | .address F _ _ a value input static => callAddr G F n a value input static plan
  | .entry _ _ a sender value input static c depth saved =>
    enterInstance G n a sender value input static c depth saved plan
  | .environment _ _ depth static => envLoop G n depth static plan
  | .dispatch F _ _ input => Solidity.Source.dispatch G F n input plan

/-- Erasure of a legacy operation in a program without annotations. The
decorated run equals the original run at the same horizon, as one computation:
the result, the ordinary failure and the complete state are the same. -/
theorem legacy_action {E Γ α} (G : Glob E) (program : Program G.prog) (clean : program.Unannotated)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (invocation : Invocation E Γ α)
    (legacy : Legacy invocation) :
    invocation.run G program plan n = AM.lift (source G plan n invocation) := by
  have h := family_legacy G program clean plan n
  cases invocation with
  | expression F known path calls e => exact h.expression F known path calls e
  | pair F known path calls a b => exact h.pair F known path calls a b
  | args F known path calls es => exact h.args F known path calls es
  | converted F known path calls es => exact h.converted F known path calls es
  | reversed F known path calls es => exact h.reversed F known path calls es
  | location F known path calls l => exact h.location F known path calls l
  | builtin F known path calls b args τ => exact h.builtin F known path calls b args τ
  | pay F known path calls a value => exact h.pay F known path calls a value
  | statement F known path calls nps ph s locals =>
    exact h.statement F known path calls nps ph s legacy.1 legacy.2 locals
  | items F known path calls nps ph s locals =>
    exact h.items F known path calls nps ph s legacy.1 legacy.2 locals
  | loop F known path calls nps ph cond post body locals =>
    exact h.loop F known path calls nps ph cond post body legacy.1 legacy.2 locals
  | modifiers F known body decorated mods locals bodyPath modsPath calls =>
    exact h.modifiers F known body decorated legacy mods locals bodyPath modsPath calls
  | internal F known path calls d values rs => exact h.internal F known path calls d values rs
  | library F path calls d values rs => exact h.library F path calls d values rs
  | address F path calls a value input static => exact h.address F path calls a value input static
  | entry path calls a sender value input static c depth saved =>
    exact h.entry path calls a sender value input static c depth saved
  | environment path calls depth static => exact h.environment path calls depth static
  | dispatch F path calls input => exact h.dispatch F path calls input

/-- Erasure on one starting state: the observable outcome and the exact
post-state, which holds the event trace, are those of the original run. -/
theorem legacy_run {E Γ α} (G : Glob E) (program : Program G.prog) (clean : program.Unannotated)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (invocation : Invocation E Γ α)
    (legacy : Legacy invocation) (before : State E Γ) :
    AM.forget ((invocation.run G program plan n).run before) =
      some ((source G plan n invocation).run before) := by
  rw [legacy_action G program clean plan n invocation legacy, AM.lift_run, AM.forget_inject]

/-- A legacy operation never refuses. Its timeout, stuck, revert and panic
results stay ordinary Source failures. -/
theorem legacy_not_refused {E Γ α} (G : Glob E) (program : Program G.prog) (clean : program.Unannotated)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (invocation : Invocation E Γ α)
    (legacy : Legacy invocation) (before : State E Γ) (receipt : Refusal E) :
    ¬ (Config.of n invocation before).Refused G program plan receipt := by
  intro refused
  have projected := legacy_run G program clean plan n invocation legacy before
  have same : ((invocation.run G program plan n).run before).1 = .error (.refused receipt) := refused
  unfold AM.forget at projected
  rw [same] at projected
  contradiction

/-- Every original program run from the Source environment loop is preserved,
for every plan, depth and state. No premise restricts the original program. -/
theorem legacy_environment {E} (G : Glob E) (plan : FailureExecution.RuntimePlan) (n : Nat)
    (path : List Nat) (calls : List Decl) (depth : Nat) (static : Bool) (before : State E []) :
    AM.forget (((Invocation.environment path calls depth static).run G (Program.legacy G.prog) plan n).run
      before) = some ((envLoop G n depth static plan).run before) :=
  legacy_run G (Program.legacy G.prog) (Program.unannotated_legacy G.prog) plan n
    (.environment path calls depth static) True.intro before

/-! ### Controls through the handoff -/

/-- A legacy program run from the environment loop never refuses. -/
example {E} (G : Glob E) (plan : FailureExecution.RuntimePlan) (n : Nat) (path : List Nat)
    (calls : List Decl) (depth : Nat) (static : Bool) (before : State E []) (receipt : Refusal E) :
    ¬ (Config.of n (.environment path calls depth static) before).Refused G (Program.legacy G.prog) plan
      receipt := by
  intro refused
  have projected := legacy_environment G plan n path calls depth static before
  have same : (((Invocation.environment path calls depth static).run G (Program.legacy G.prog) plan n).run
    before).1 = .error (.refused receipt) := refused
  unfold AM.forget at projected
  rw [same] at projected
  contradiction

/-- Refusal reached only after loop-state mutation. The guard is true at loop
entry. The handoff gives the first horizon and the path to the guard inside
the loop body, and every horizon from twelve on returns the same receipt. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let run := fun n => ((Invocation.items F true [] [] 0 none (FamilyExamples.loopItems E)
      (.cons (.bool true) .nil)).run G (Program.legacy G.prog) none n).run (.nil, state)
    let next : Items E [] false ⟨true, false⟩ [.bool] [.bool] := .nil
    let atGuard : State E [.bool] := (.cons (.bool false) .nil, state)
    let receipt : Refusal E := ⟨[.bool],
      ⟨.items (FamilyExamples.loopGuard E) next, [0, 1, 0, 1], [], G, F, 0, none, none, true⟩, atGuard, atGuard⟩;
      (∃ first count terminal, first ≤ 12 ∧
        RefusalPath G (Program.legacy G.prog) none (CompleteEdge G (Program.legacy G.prog) none) receipt count
          (Config.of first (.items F true [] [] 0 none (FamilyExamples.loopItems E)
            (.cons (.bool true) .nil)) (.nil, state)) terminal ∧
        Leaf G (Program.legacy G.prog) none terminal receipt) ∧
      (run 0).1 = .error (.source .timeout) ∧
      ∀ m, 12 ≤ m → run m = (.error (.refused receipt), (.nil, state)) := by
  intro run next atGuard receipt
  have refused := FamilyExamples.loop_refusal G F state
  dsimp only at refused
  refine ⟨?_, rfl, ?_⟩
  · obtain ⟨first, count, terminal, le, visited, leaf, _⟩ :=
      refusal_handoff G (Program.legacy G.prog) none (.items F true [] [] 0 none
        (FamilyExamples.loopItems E) (.cons (.bool true) .nil)) (.nil, state) 12 _
        (congrArg Prod.fst refused)
    exact ⟨first, count, terminal, le, visited, leaf⟩
  · intro m more
    rcases refusal_separate G (Program.legacy G.prog) none (.items F true [] [] 0 none
        (FamilyExamples.loopItems E) (.cons (.bool true) .nil)) (.nil, state) 12 _
        (congrArg Prod.fst refused) m with ⟨lt, _⟩ | same
    · omega
    · exact same.trans refused

/-- Refusal inside an entered callee. The caller expression holds no guard; the
receipt names the resolved declaration and the checked callee frame. The same result
holds at every horizon from eight on, the handoff path ends at the callee
guard, the only ordinary failure is the timeout of a smaller horizon, no
horizon completes and every refusing horizon returns this receipt. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let call : Invocation E [] (RVal E.layout (.ret [])) :=
      .expression F true [] [] (.call FamilyExamples.calleeDecl (by rfl) .nil)
    let run := fun n => (call.run (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none n).run
      (.nil, state)
    let next : Items E [] false .body [] [] := .nil
    let receipt : Refusal E := ⟨[], ⟨.items (FamilyExamples.calleeGuard E) next, [1, 0, 0],
      [FamilyExamples.calleeDecl], FamilyExamples.calleeGlob G, { F with checked := true }, 0, none, none, true⟩,
      (.nil, state), (.nil, state)⟩;
      (∃ first count terminal, first ≤ 8 ∧
        RefusalPath (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none
          (CompleteEdge (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none) receipt count
          (Config.of first call (.nil, state)) terminal ∧
        Leaf (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none terminal receipt) ∧
      (∀ m, 8 ≤ m → run m = (.error (.refused receipt), (.nil, state))) ∧
      (∀ m why, (run m).1 = .error (.source why) → why = .timeout ∧ m < 8) ∧
      (∀ m value, (run m).1 ≠ .ok value) ∧
      (∀ m other, (Config.of m call (.nil, state)).Refused (FamilyExamples.calleeGlob G)
        (FamilyExamples.calleeProgram G) none other → other = receipt) ∧
      ¬ Diverges (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none call (.nil, state) := by
  intro call run next receipt
  have refused := FamilyExamples.callee_refusal G F state
  dsimp only at refused
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨first, count, terminal, le, visited, leaf, _⟩ :=
      refusal_handoff (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none call
        (.nil, state) 8 _ (congrArg Prod.fst refused)
    exact ⟨first, count, terminal, le, visited, leaf⟩
  · intro m more
    rcases refusal_separate (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none call
        (.nil, state) 8 _ (congrArg Prod.fst refused) m with ⟨lt, _⟩ | same
    · omega
    · exact same.trans refused
  · exact refusal_not_ordinary (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none call
      (.nil, state) 8 _ (congrArg Prod.fst refused)
  · exact refusal_not_completed (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none call
      (.nil, state) 8 _ (congrArg Prod.fst refused)
  · exact fun m other again => refusal_unique (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G)
      none call (.nil, state) 8 m _ other (congrArg Prod.fst refused) again
  · exact refusal_not_divergent (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none call
      (.nil, state) 8 _ (congrArg Prod.fst refused)

/-- Insufficient fuel is a timeout for every operation, annotated or not, and
is not a refusal. -/
example {E Γ α} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (invocation : Invocation E Γ α) (before : State E Γ) (receipt : Refusal E) :
    (invocation.run G program plan 0).run before = (.error (.source .timeout), before) ∧
      ¬ (Config.of 0 invocation before).Refused G program plan receipt := by
  refine ⟨Invocation.run_zero G program plan invocation before, fun refused => ?_⟩
  exact Nat.lt_irrefl 0 (Config.refused_positive G program plan _ receipt refused)

/-- Normal completion with a true guard keeps its mutation and is the result
at every horizon from eight on. -/
example {E} (G : Glob E) (F : Fr) (state : St E) (m : Nat) (more : 8 ≤ m) :
    let items : Items E [] false .body [.bool] [.bool] :=
      .assume ⟨"true", .assign (.local .here) (.bool true)⟩ .nil
    ((Invocation.items F true [] [] 0 none items (.cons (.bool false) .nil)).run G
      (Program.legacy G.prog) none m).run (.nil, state) =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) := by
  intro items
  have completed := FamilyExamples.true_completion G F state
  dsimp only at completed
  rcases settled G (Program.legacy G.prog) none
      (.items F true [] [] 0 none items (.cons (.bool false) .nil)) (.nil, state) 8
      (by intro timeout; have h := (congrArg Prod.fst completed).symm.trans timeout; cases h) m with
    ⟨lt, _⟩ | same
  · omega
  · exact same.trans completed

/-- Ordinary failure. A legacy panic stays the same panic with the same state
at every horizon from twelve on, and no horizon turns it into a refusal. -/
example {E} (G : Glob E) (F : Fr) (state : St E) (m : Nat) (receipt : Refusal E) :
    let panic : RItems E [] false .body [] [] :=
      .stmt (.expr (.builtin .assert (.cons (.bool false) .nil) rfl)) .nil
    let invocation : Invocation E [] (Out E.layout [] []) := .items F true [] [] 0 none (.legacy panic) .nil
    (12 ≤ m → (invocation.run G (Program.legacy G.prog) none m).run (.nil, state) =
      (.error (.source (.revert (panicData .assert))), (.nil, state))) ∧
    ¬ (Config.of m invocation (.nil, state)).Refused G (Program.legacy G.prog) none receipt := by
  intro panic invocation
  have failed := (FamilyExamples.ordinary_failures G F state).1
  refine ⟨fun more => ?_, ?_⟩
  · rcases settled G (Program.legacy G.prog) none invocation (.nil, state) 12
        (by intro timeout; have h := (congrArg Prod.fst failed).symm.trans timeout; cases h) m with
      ⟨lt, _⟩ | same
    · omega
    · exact same.trans failed
  · exact legacy_not_refused G (Program.legacy G.prog) (Program.unannotated_legacy G.prog) none m
      invocation ⟨True.intro, Items.unannotated_legacy panic⟩ (.nil, state) receipt

end Solidity.Source.AssumptionV2.Reachability
