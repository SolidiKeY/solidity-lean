import Solidity.Correctness.Lowering.Total.ExecutionObservation
import Solidity.Source.AssumptionV2.Reachability

/-! Recursive refusal receipts of the execution observation.

Every assumption refusal the recursive Source observation returns at a horizon
is the receipt created by one actual typed assumption site. The site is reached
from the observed root through actual evaluator edges (statement/item, loop
iteration, entered call, modifier, dispatch child), each of which consumes one
unit of horizon and returns the identical receipt. Conversely a refusal that
the evaluator returns is never reported as a timeout, at that horizon or any
larger one.

Scope of the converse: it is stated for refusals the evaluator returns at the
observed configuration (first horizon, persistence, never a timeout). The
landed `RefusalPath` records each parent's own refusal; no law deriving a
parent's refusal from a refusing child alone is proved here. The segment link
covers the canonical guard-prefix shape with legacy program bodies only. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceipt

open Source.AssumptionV2 Source.AssumptionV2.Traversal

/-- The evaluator case a visited configuration belongs to. -/
inductive Origin where
  | expression
  | statement
  | item
  | loopIteration
  | modifier
  | enteredCall
  | dispatchChild
  deriving DecidableEq, Repr

/-- A statement invocation is a loop iteration exactly when the statement it
runs is a loop, decorated or legacy. `while` and `do` iterate through the
statement invocation itself; `for` also iterates through the loop invocation. -/
def statementOrigin {E R M k Γ Δ} : Source.AssumptionV2.Stmt E R M k Γ Δ → Origin
  | .whileLoop .. | .doWhile .. | .forLoop ..
  | .legacy (.whileLoop ..) | .legacy (.doWhile ..) | .legacy (.forLoop ..) => .loopIteration
  | _ => .statement

theorem statementOrigin_cases {E R M k Γ Δ} (s : Source.AssumptionV2.Stmt E R M k Γ Δ) :
    statementOrigin s = .loopIteration ∨ statementOrigin s = .statement := by
  cases s with
  | legacy inner => cases inner <;> first | exact .inl rfl | exact .inr rfl
  | _ => first | exact .inl rfl | exact .inr rfl

/-- Classification by the actual typed invocation, never by a label. -/
def originOf {E Γ α} : Invocation E Γ α → Origin
  | .expression .. | .pair .. | .args .. | .converted .. | .reversed ..
  | .location .. | .builtin .. | .pay .. => .expression
  | .statement _ _ _ _ _ _ s _ => statementOrigin s
  | .items .. => .item
  | .loop .. => .loopIteration
  | .modifiers .. => .modifier
  | .internal .. | .library .. | .address .. | .entry .. | .environment .. => .enteredCall
  | .dispatch .. => .dispatchChild

/-- The callback chain of active entered declarations at an invocation. -/
def callsOf {E Γ α} : Invocation E Γ α → List Source.Decl
  | .expression _ _ _ calls _ | .pair _ _ _ calls _ _ | .args _ _ _ calls _
  | .converted _ _ _ calls _ | .reversed _ _ _ calls _ | .location _ _ _ calls _
  | .builtin _ _ _ calls _ _ _ | .pay _ _ _ calls _ _
  | .statement _ _ _ calls _ _ _ _ | .items _ _ _ calls _ _ _ _
  | .loop _ _ _ calls _ _ _ _ _ _ | .modifiers _ _ _ _ _ _ _ _ calls
  | .internal _ _ _ calls _ _ _ | .library _ _ calls _ _ _
  | .address _ _ calls _ _ _ _ | .entry _ calls _ _ _ _ _ _ _ _
  | .environment _ calls _ _ | .dispatch _ _ calls _ => calls

def origin {E} (config : Config E) : Origin := originOf config.invocation

def calls {E} (config : Config E) : List Source.Decl := callsOf config.invocation

/-- Exactly the internal call invocations, which enter a looked-up body. -/
def internalOf {E Γ α} : Invocation E Γ α → Bool
  | .internal .. => true
  | _ => false

def entersInternal {E} (config : Config E) : Bool := internalOf config.invocation

/-- A statement configuration has one of the two statement origins. -/
theorem statement_cases {E R M k Γ Δ} {n : Nat} {F : Source.Fr} {known : Bool} {path : List Nat}
    {chain : List Source.Decl} {nps : Nat} {ph : Option (Continuation E)}
    {s : Source.AssumptionV2.Stmt E R M k Γ Δ} {locals : Source.Locals E.layout Γ}
    {before : Source.AssumptionV2.State E []} {o : Origin}
    (kind : origin (Config.of n (.statement F known path chain nps ph s locals) before) = o) :
    o = .loopIteration ∨ o = .statement := by
  subst kind
  exact statementOrigin_cases s

/-- The receipt data an assumption site creates, as a function of the actual
invocation: its typed continuation, origin path, callback chain, global
context, frame, modifier depth, erased placeholder, runtime plan and calldata
knowledge, together with the local and global state the guard starts from. -/
def creationOf {E Γ α} (G : Source.Glob E) (plan : Source.FailureExecution.RuntimePlan)
    (invocation : Invocation E Γ α) (before : Source.AssumptionV2.State E Γ) :
    Option (Σ ctx, Point E ctx × Source.AssumptionV2.State E ctx) :=
  match invocation with
  | .items F known path calls nps ph (.assume guard next) locals =>
    some ⟨_, point G plan F known nps ph path calls (.items guard next), (locals, before.2)⟩
  | .statement F known path calls nps ph (.assume guard next) locals =>
    some ⟨_, point G plan F known nps ph path calls (.statement guard next), (locals, before.2)⟩
  | _ => none

def creation {E} (G : Source.Glob E) (plan : Source.FailureExecution.RuntimePlan)
    (config : Config E) : Option (Σ ctx, Point E ctx × Source.AssumptionV2.State E ctx) :=
  creationOf G plan config.invocation config.before

section Exact

variable {E : Source.Env} {G : Source.Glob E} {program : Program G.prog}
  {plan : Source.FailureExecution.RuntimePlan}

/-- A creation leaf fixes the whole receipt. The guard is evaluated to false by
the recursive family at the predecessor fuel, from exactly the receipt's
`before` state to its `after` state, and every execution input stored in the
receipt is the one of the actual site. -/
theorem leaf_exact {terminal : Config E} {receipt : Refusal E}
    (leaf : Leaf G program plan terminal receipt) :
    ∃ fuel, terminal.fuel = fuel + 1 ∧
      creation G plan terminal = some ⟨receipt.ctx, receipt.point, receipt.before⟩ ∧
      (origin terminal = .item ∨ origin terminal = .statement) ∧
      calls terminal = receipt.point.calls ∧
      receipt.point.global = G ∧ receipt.point.plan = plan ∧
      receipt.before.2 = terminal.before.2 ∧
      (((family G program plan fuel).blockCalls receipt.point.calldataKnown).boolean
        receipt.point.frame (receipt.point.path ++ [0]) receipt.point.calls
        receipt.point.site.guard.expression).run receipt.before = (.ok false, receipt.after) ∧
      terminal.run G program plan =
        (.error (.refused receipt), (terminal.before.1, receipt.after.2)) := by
  have run := leaf.run_eq
  cases leaf with
  | items n F known path calls nps ph guard next locals before after evaluation =>
    exact ⟨n, rfl, rfl, .inl rfl, rfl, rfl, rfl, rfl, evaluation, run⟩
  | statement n F known path calls nps ph guard next locals before after evaluation =>
    exact ⟨n, rfl, rfl, .inr rfl, rfl, rfl, rfl, rfl, evaluation, run⟩

/-- Two creation leaves at one configuration raise one receipt. -/
theorem leaf_unique {terminal : Config E} {first second : Refusal E}
    (a : Leaf G program plan terminal first) (b : Leaf G program plan terminal second) :
    first = second := by
  have left := a.refused
  have right := b.refused
  unfold Config.Refused at left right
  rw [left] at right
  exact Halt.refused.inj (Except.error.inj right)

/-- Every configuration on a path is visited at its exact predecessor fuel and
returns the same receipt from its own retained local and global state. -/
theorem visited {receipt : Refusal E} {count : Nat} {root terminal : Config E}
    (path : RefusalPath G program plan (AggregateEdge G program plan) receipt count root terminal)
    (depth : Nat) (within : depth ≤ count) :
    ∃ site, RefusalPath G program plan (AggregateEdge G program plan) receipt depth root site ∧
      RefusalPath G program plan (AggregateEdge G program plan) receipt (count - depth) site terminal ∧
      site.fuel + depth = root.fuel ∧ site.Refused G program plan receipt := by
  induction path generalizing depth with
  | nil node refused =>
    have zero : depth = 0 := Nat.le_zero.mp within
    subst zero
    exact ⟨node, .nil node refused, .nil node refused, rfl, refused⟩
  | @cons count parent child terminal refused selected rest ih =>
    cases depth with
    | zero => exact ⟨parent, .nil parent refused, .cons refused selected rest, rfl, refused⟩
    | succ depth =>
      obtain ⟨site, first, later, fuel, reached⟩ := ih depth (Nat.le_of_succ_le_succ within)
      refine ⟨site, .cons refused selected first, ?_, ?_, reached⟩
      · rw [Nat.succ_sub_succ]
        exact later
      · have step := selected
        have smaller : child.fuel + 1 = parent.fuel := by
          cases step <;> rename_i edge <;> first
            | exact edge.fuel
            | exact edge.fuel.symm
        omega

/-- A visited configuration that is not itself the creation leaf is left through
an actual evaluator edge to a child at predecessor fuel refusing the receipt. -/
theorem descend {receipt : Refusal E} {count : Nat} {site terminal : Config E}
    (path : RefusalPath G program plan (AggregateEdge G program plan) receipt count site terminal)
    (leaf : Leaf G program plan terminal receipt)
    (recursive : origin site ≠ .item ∧ origin site ≠ .statement) :
    ∃ child rest, count = rest + 1 ∧ AggregateEdge G program plan site child ∧
      child.fuel + 1 = site.fuel ∧ child.Refused G program plan receipt ∧
      RefusalPath G program plan (AggregateEdge G program plan) receipt rest child terminal := by
  cases path with
  | nil _ refused =>
    obtain ⟨_, _, _, kind, _⟩ := leaf_exact leaf
    rcases kind with item | statement
    · exact (recursive.1 item).elim
    · exact (recursive.2 statement).elim
  | @cons rest _ child _ refused selected later =>
    refine ⟨child, rest, rfl, selected, ?_, later.root_refused, later⟩
    cases selected <;> rename_i edge <;> first
      | exact edge.fuel
      | exact edge.fuel.symm

/-- A loop-iteration configuration is left only through an actual loop edge
or the loop statement's own edge. The edge retains which child was selected. -/
theorem loop_edge {parent child : Config E} (kind : origin parent = .loopIteration)
    (edge : AggregateEdge G program plan parent child) :
    LoopEdge G program plan parent child ∨ StatementEdge G program plan parent child := by
  cases edge <;> rename_i selected <;> first
    | exact .inl selected
    | exact .inr selected
    | (cases selected <;> first | cases kind | (rcases statement_cases kind with h | h <;> cases h))

/-- A modifier configuration is left only through an actual modifier edge. -/
theorem modifier_edge {parent child : Config E} (kind : origin parent = .modifier)
    (edge : AggregateEdge G program plan parent child) :
    ModifierEdge G program plan parent child := by
  cases edge <;> rename_i selected <;> first
    | exact selected
    | (cases selected <;> first | cases kind | (rcases statement_cases kind with h | h <;> cases h))

/-- A dispatch configuration is left only through an actual dispatch child. -/
theorem dispatch_edge {parent child : Config E} (kind : origin parent = .dispatchChild)
    (edge : AggregateEdge G program plan parent child) : DispatchEdge G program parent child := by
  cases edge <;> rename_i selected <;> first
    | exact selected
    | (cases selected <;> first | cases kind | (rcases statement_cases kind with h | h <;> cases h))

/-- An entered call is left only through the edge of its own call family:
internal body, library frame, address call, instance entry or environment. -/
theorem call_edge {parent child : Config E} (kind : origin parent = .enteredCall)
    (edge : AggregateEdge G program plan parent child) :
    InternalEdge G program plan parent child ∨ LibraryEdge G program plan parent child ∨
      AddressEdge G program plan parent child ∨ EntryEdge G program plan parent child ∨
      EnvironmentEdge G program plan parent child := by
  cases edge <;> rename_i selected <;> first
    | exact .inl selected
    | exact .inr (.inl selected)
    | exact .inr (.inr (.inl selected))
    | exact .inr (.inr (.inr (.inl selected)))
    | exact .inr (.inr (.inr (.inr selected)))
    | (cases selected <;> first | cases kind | (rcases statement_cases kind with h | h <;> cases h))

/-- An item configuration is left only through an actual item edge. -/
theorem item_edge {parent child : Config E} (kind : origin parent = .item)
    (edge : AggregateEdge G program plan parent child) : ItemsEdge G program plan parent child := by
  cases edge <;> rename_i selected <;> first
    | exact selected
    | (cases selected <;> first | cases kind | (rcases statement_cases kind with h | h <;> cases h))

/-- A statement configuration is left only through an actual statement edge. -/
theorem statement_edge {parent child : Config E} (kind : origin parent = .statement)
    (edge : AggregateEdge G program plan parent child) :
    StatementEdge G program plan parent child := by
  cases edge <;> rename_i selected <;> first
    | exact selected
    | (cases selected <;> first | cases kind | (rcases statement_cases kind with h | h <;> cases h))

/-- An internal call configuration is left only through its entered body. -/
theorem internal_edge {parent child : Config E} (kind : entersInternal parent = true)
    (edge : AggregateEdge G program plan parent child) :
    InternalEdge G program plan parent child := by
  cases edge <;> rename_i selected <;> first
    | exact selected
    | (cases selected <;> cases kind)

/-- Entering an internal callee reaches a modifier configuration at predecessor
fuel whose callback chain is the caller's chain with one declaration appended.
The edge itself retains the lookup, frame and locals; they are not restated. -/
theorem internal_child {parent child : Config E}
    (edge : InternalEdge G program plan parent child) :
    origin child = .modifier ∧ child.fuel + 1 = parent.fuel ∧
      ∃ entered, calls child = calls parent ++ [entered] := by
  cases edge
  exact ⟨rfl, rfl, _, rfl⟩

/-- Every modifier edge reaches, at predecessor fuel, either items (the body or
a selected modifier body) or the expression evaluation of modifier arguments. -/
theorem modifier_child {parent child : Config E}
    (edge : ModifierEdge G program plan parent child) :
    child.fuel + 1 = parent.fuel ∧
      (origin child = .item ∨ origin child = .expression) := by
  cases edge
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inr rfl⟩
  · exact ⟨rfl, .inl rfl⟩

/-- Every visited loop iteration hands the receipt to an actual loop child at
its predecessor fuel; the loop itself is never the creating site. -/
theorem loop_site {receipt : Refusal E} {count : Nat} {site terminal : Config E}
    (path : RefusalPath G program plan (AggregateEdge G program plan) receipt count site terminal)
    (leaf : Leaf G program plan terminal receipt) (kind : origin site = .loopIteration) :
    ∃ child rest, count = rest + 1 ∧
      (LoopEdge G program plan site child ∨ StatementEdge G program plan site child) ∧
      child.fuel + 1 = site.fuel ∧ child.Refused G program plan receipt ∧
      RefusalPath G program plan (AggregateEdge G program plan) receipt rest child terminal := by
  obtain ⟨child, rest, more, edge, fuel, refused, later⟩ :=
    descend path leaf ⟨by rw [kind]; decide, by rw [kind]; decide⟩
  exact ⟨child, rest, more, loop_edge kind edge, fuel, refused, later⟩

/-- Every visited modifier configuration hands the receipt to its actual child. -/
theorem modifier_site {receipt : Refusal E} {count : Nat} {site terminal : Config E}
    (path : RefusalPath G program plan (AggregateEdge G program plan) receipt count site terminal)
    (leaf : Leaf G program plan terminal receipt) (kind : origin site = .modifier) :
    ∃ child rest, count = rest + 1 ∧ ModifierEdge G program plan site child ∧
      child.fuel + 1 = site.fuel ∧ child.Refused G program plan receipt ∧
      RefusalPath G program plan (AggregateEdge G program plan) receipt rest child terminal := by
  obtain ⟨child, rest, more, edge, fuel, refused, later⟩ :=
    descend path leaf ⟨by rw [kind]; decide, by rw [kind]; decide⟩
  exact ⟨child, rest, more, modifier_edge kind edge, fuel, refused, later⟩

/-- Every visited dispatch hands the receipt to its actual dispatch child. -/
theorem dispatch_site {receipt : Refusal E} {count : Nat} {site terminal : Config E}
    (path : RefusalPath G program plan (AggregateEdge G program plan) receipt count site terminal)
    (leaf : Leaf G program plan terminal receipt) (kind : origin site = .dispatchChild) :
    ∃ child rest, count = rest + 1 ∧ DispatchEdge G program site child ∧
      child.fuel + 1 = site.fuel ∧ child.Refused G program plan receipt ∧
      RefusalPath G program plan (AggregateEdge G program plan) receipt rest child terminal := by
  obtain ⟨child, rest, more, edge, fuel, refused, later⟩ :=
    descend path leaf ⟨by rw [kind]; decide, by rw [kind]; decide⟩
  exact ⟨child, rest, more, dispatch_edge kind edge, fuel, refused, later⟩

/-- Every visited entered call hands the receipt to the actual entered child. -/
theorem call_site {receipt : Refusal E} {count : Nat} {site terminal : Config E}
    (path : RefusalPath G program plan (AggregateEdge G program plan) receipt count site terminal)
    (leaf : Leaf G program plan terminal receipt) (kind : origin site = .enteredCall) :
    ∃ child rest, count = rest + 1 ∧
      (InternalEdge G program plan site child ∨ LibraryEdge G program plan site child ∨
        AddressEdge G program plan site child ∨ EntryEdge G program plan site child ∨
        EnvironmentEdge G program plan site child) ∧
      child.fuel + 1 = site.fuel ∧ child.Refused G program plan receipt ∧
      RefusalPath G program plan (AggregateEdge G program plan) receipt rest child terminal := by
  obtain ⟨child, rest, more, edge, fuel, refused, later⟩ :=
    descend path leaf ⟨by rw [kind]; decide, by rw [kind]; decide⟩
  exact ⟨child, rest, more, call_edge kind edge, fuel, refused, later⟩

/-- Every refusal a configuration returns is the receipt of one actual creation
site, reached through typed evaluator edges that each consume one horizon unit.
No admission, termination, callback or continuation premise is used. -/
theorem refusal_receipt (root : Config E) (receipt : Refusal E)
    (refused : root.Refused G program plan receipt) :
    ∃ count terminal,
      RefusalPath G program plan (AggregateEdge G program plan) receipt count root terminal ∧
      Leaf G program plan terminal receipt ∧ count < root.fuel ∧
      count + terminal.fuel = root.fuel := by
  obtain ⟨count, terminal, path, leaf, bound, fuel, _⟩ :=
    Reachability.reached G program plan root receipt refused
  exact ⟨count, terminal, path, leaf, bound, fuel⟩

/-- Refusal at a configuration is exactly a path to a creation leaf. -/
theorem refused_iff (root : Config E) (receipt : Refusal E) :
    root.Refused G program plan receipt ↔
      ∃ count terminal,
        RefusalPath G program plan (AggregateEdge G program plan) receipt count root terminal ∧
        Leaf G program plan terminal receipt := by
  constructor
  · intro refused
    obtain ⟨count, terminal, path, leaf, _⟩ := refusal_receipt root receipt refused
    exact ⟨count, terminal, path, leaf⟩
  · rintro ⟨_, _, path, _⟩
    exact path.root_refused

end Exact

section Horizon

variable {E : Source.Env} {Γ : Source.RCtx} {α : Type} {G : Source.Glob E}
  {program : Program G.prog} {plan : Source.FailureExecution.RuntimePlan}

/-- A refusal has a first horizon. Every smaller horizon is a finite timeout,
and every horizon from the first on returns the identical complete result:
the same receipt and the same post-state. -/
theorem refusal_first (invocation : Invocation E Γ α) (before : Source.AssumptionV2.State E Γ)
    (n : Nat) (receipt : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt) :
    ∃ first, 0 < first ∧ first ≤ n ∧
      (Config.of first invocation before).Refused G program plan receipt ∧
      (∀ k, k < first → ((Config.of k invocation before).run G program plan).1 =
        .error (.source .timeout)) ∧
      (∀ m, first ≤ m → (Config.of m invocation before).run G program plan =
        (Config.of n invocation before).run G program plan) := by
  obtain ⟨first, terminal, count, le, trace, earlier, later⟩ :=
    aggregate_refusal_first G program plan invocation before n receipt refused
  exact ⟨first, Config.refused_positive G program plan _ receipt trace.root_refused, le,
    trace.root_refused, earlier, later⟩

/-- A refusal is never replaced: every larger horizon keeps the whole result. -/
theorem refusal_persistent (invocation : Invocation E Γ α)
    (before : Source.AssumptionV2.State E Γ) {n m : Nat} (more : n ≤ m) (receipt : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt) :
    (Config.of m invocation before).run G program plan =
      (Config.of n invocation before).run G program plan := by
  obtain ⟨first, _, le, _, _, later⟩ := refusal_first invocation before n receipt refused
  exact later m (Nat.le_trans le more)

/-- An actual refusal is observed as that refusal, never as a timeout, at its
horizon and at every larger one. -/
theorem refusal_not_timeout (invocation : Invocation E Γ α)
    (before : Source.AssumptionV2.State E Γ) {n m : Nat} (more : n ≤ m) (receipt : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt) :
    (Config.of m invocation before).Refused G program plan receipt ∧
      ((Config.of m invocation before).run G program plan).1 ≠ .error (.source .timeout) := by
  have same := refusal_persistent invocation before more receipt refused
  have kept : (Config.of m invocation before).Refused G program plan receipt := by
    unfold Config.Refused
    rw [same]
    exact refused
  refine ⟨kept, fun timeout => ?_⟩
  unfold Config.Refused at kept
  rw [kept] at timeout
  cases timeout

/-- Below a refusal there are only two observations: a finite timeout, or the
identical refusal. No smaller horizon reports another result. -/
theorem smaller_horizon (invocation : Invocation E Γ α)
    (before : Source.AssumptionV2.State E Γ) {k n : Nat} (receipt : Refusal E)
    (refused : (Config.of n invocation before).Refused G program plan receipt) :
    ((Config.of k invocation before).run G program plan).1 = .error (.source .timeout) ∨
      (Config.of k invocation before).run G program plan =
        (Config.of n invocation before).run G program plan := by
  obtain ⟨first, _, _, _, earlier, later⟩ := refusal_first invocation before n receipt refused
  rcases Nat.lt_or_ge k first with small | large
  · exact .inl (earlier k small)
  · exact .inr (later k large)

end Horizon

/-! The recursive execution observation of a decorated Source program. -/
section Observation

variable {s : SourceProgram} {e : SourceExecution s}

/-- Every assumption refusal the recursive observation returns at horizon `n`
carries the receipt of the actual site that raised it. The site is reached from
the observed root in `count` evaluator steps and evaluates its guard to false
at predecessor fuel `fuel`, with `count + fuel + 1 = n`. The receipt holds the
site's typed continuation, path, callback chain, global context, frame,
placeholder, plan, calldata knowledge and both local/global states. -/
theorem execute_refusal_receipt (d : LoopExhaustionReference.Recursive.Decoration s e) (n : Nat)
    (receipt : Refusal s.env) (refused : (LoopExhaustionReference.Recursive.execute d n).1 = .error (.refused receipt)) :
    ∃ count terminal fuel,
      RefusalPath e.glob d.program e.plan (AggregateEdge e.glob d.program e.plan) receipt count
        (LoopExhaustionReference.Recursive.root d n) terminal ∧
      Leaf e.glob d.program e.plan terminal receipt ∧
      terminal.fuel = fuel + 1 ∧ count + (fuel + 1) = n ∧
      creation e.glob e.plan terminal = some ⟨receipt.ctx, receipt.point, receipt.before⟩ ∧
      calls terminal = receipt.point.calls ∧
      receipt.point.global = e.glob ∧ receipt.point.plan = e.plan ∧
      receipt.before.2 = terminal.before.2 ∧
      (((family e.glob d.program e.plan fuel).blockCalls receipt.point.calldataKnown).boolean
        receipt.point.frame (receipt.point.path ++ [0]) receipt.point.calls
        receipt.point.site.guard.expression).run receipt.before = (.ok false, receipt.after) ∧
      terminal.run e.glob d.program e.plan =
        (.error (.refused receipt), (terminal.before.1, receipt.after.2)) := by
  obtain ⟨count, terminal, path, leaf, _, total⟩ :=
    refusal_receipt (LoopExhaustionReference.Recursive.root d n) receipt refused
  obtain ⟨fuel, positive, created, _, chain, global, planned, state, evaluation, run⟩ :=
    leaf_exact leaf
  refine ⟨count, terminal, fuel, path, leaf, positive, ?_, created, chain, global, planned,
    state, evaluation, run⟩
  rw [positive] at total
  exact total

/-- Exhaustion of the observation is exactly a reached creation leaf. -/
theorem exhausted_iff_receipt (d : LoopExhaustionReference.Recursive.Decoration s e) (n : Nat) :
    LoopExhaustionReference.Recursive.Exhausted d n ↔
      ∃ receipt count terminal,
        RefusalPath e.glob d.program e.plan (AggregateEdge e.glob d.program e.plan) receipt count
          (LoopExhaustionReference.Recursive.root d n) terminal ∧
        Leaf e.glob d.program e.plan terminal receipt := by
  constructor
  · rintro ⟨receipt, refused⟩
    exact ⟨receipt, (refused_iff (LoopExhaustionReference.Recursive.root d n) receipt).mp refused⟩
  · rintro ⟨receipt, found⟩
    exact ⟨receipt, (refused_iff (LoopExhaustionReference.Recursive.root d n) receipt).mpr found⟩

/-- A refusal the evaluator returns at any horizon is observed as that refusal
at every larger horizon, with the entire result; it is never a timeout. -/
theorem execute_refusal_observed (d : LoopExhaustionReference.Recursive.Decoration s e) {n m : Nat} (more : n ≤ m)
    (receipt : Refusal s.env) (refused : (LoopExhaustionReference.Recursive.execute d n).1 = .error (.refused receipt)) :
    LoopExhaustionReference.Recursive.execute d m = LoopExhaustionReference.Recursive.execute d n ∧
      (LoopExhaustionReference.Recursive.execute d m).1 = .error (.refused receipt) ∧ ¬ LoopExhaustionReference.Recursive.TimedOut d m := by
  have same : LoopExhaustionReference.Recursive.execute d m = LoopExhaustionReference.Recursive.execute d n :=
    refusal_persistent _ _ more receipt refused
  refine ⟨same, by rw [same]; exact refused, fun timeout => ?_⟩
  unfold LoopExhaustionReference.Recursive.TimedOut at timeout
  rw [same, refused] at timeout
  cases timeout

/-- The first refusing horizon: all smaller horizons time out, and all horizons
from it on return the identical observation. -/
theorem execute_refusal_first (d : LoopExhaustionReference.Recursive.Decoration s e) (n : Nat)
    (receipt : Refusal s.env) (refused : (LoopExhaustionReference.Recursive.execute d n).1 = .error (.refused receipt)) :
    ∃ first, 0 < first ∧ first ≤ n ∧
      (LoopExhaustionReference.Recursive.execute d first).1 = .error (.refused receipt) ∧
      (∀ k, k < first → LoopExhaustionReference.Recursive.TimedOut d k) ∧
      (∀ m, first ≤ m → LoopExhaustionReference.Recursive.execute d m = LoopExhaustionReference.Recursive.execute d n) :=
  refusal_first _ _ n receipt refused

/-- An ordinary Source failure of the observation is not a refusal and carries
no receipt, at its horizon and at every larger one. -/
theorem execute_failure_observed (d : LoopExhaustionReference.Recursive.Decoration s e) {n m : Nat} (more : n ≤ m)
    (why : Source.Halt) (ordinary : why ≠ .timeout)
    (failed : (LoopExhaustionReference.Recursive.execute d n).1 = .error (.source why)) :
    LoopExhaustionReference.Recursive.execute d m = LoopExhaustionReference.Recursive.execute d n ∧ ¬ LoopExhaustionReference.Recursive.Exhausted d m := by
  have same : LoopExhaustionReference.Recursive.execute d m = LoopExhaustionReference.Recursive.execute d n := by
    rcases LoopExhaustionReference.Recursive.execute_below d more with timeout | same
    · unfold LoopExhaustionReference.Recursive.TimedOut at timeout
      rw [failed] at timeout
      exact (ordinary (Source.AssumptionV2.Halt.source.inj (Except.error.inj timeout))).elim
    · exact same.symm
  refine ⟨same, ?_⟩
  rintro ⟨receipt, refused⟩
  rw [same, failed] at refused
  cases refused

end Observation

/-! The canonical guard prefix: the segment observation and the recursive
observation raise linked receipts. Kept from the rescued prefix proof. -/
section Prefix

open AnnotationInputProposal

/-- The actual closed recursive prefix step, before any refusal projection.
The receipt retains its typed continuation, runtime metadata and both states. -/
theorem recursive_guardPrefix_step {E R M k Γ Δ} (G : Source.Glob E)
    (F : Source.Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (entry : String × Source.RExpr E Γ .bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (path : List Nat)
    (calls : List Source.Decl) :
    ((family G (Program.legacy G.prog) plan (n + 1)).items F known path calls nps ph
      (recursiveGuardPrefix (entry :: guards) rest) locals).run state =
    match (LoopExhaustionReference.guardRun G F n entry.2 plan known).run (locals, state.2) with
    | (.error why, after) => (.error (.source why), (state.1, after.2))
    | (.ok false, after) =>
      (.error (.refused ⟨Γ, Traversal.point G plan F known nps ph path calls
        (.items ⟨entry.1, entry.2⟩ (recursiveGuardPrefix guards rest)), (locals, state.2), after⟩),
        (state.1, after.2))
    | (.ok true, after) =>
      ((family G (Program.legacy G.prog) plan n).items F known (path ++ [1]) calls nps ph
        (recursiveGuardPrefix guards rest) after.1).run (state.1, after.2) := by
  simp only [recursiveGuardPrefix, List.foldr_cons, family, Family.successor,
    ItemsStep.run, Family.itemsCalls, AM.run_bind]
  dsimp only [AM.sub, AM.check, ExceptT.run, ExceptT.mk, Site.guard]
  simp only [recursive_guard_legacy]
  dsimp only [AM.lift, ExceptT.mk, AM.inject, ExceptT.run]
  rcases LoopExhaustionReference.guardRun G F n entry.2 plan known (locals, state.2) with
    ⟨result, next, after⟩
  cases result with
  | error why => rfl
  | ok accepted => cases accepted <;> rfl

/-- Actual false-guard evaluation supplies the producer's typed creation leaf,
not merely a correspondence assumption about a returned refusal. -/
theorem recursive_guardPrefix_leaf {E R M k Γ Δ} (G : Source.Glob E)
    (F : Source.Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (entry : String × Source.RExpr E Γ .bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (path : List Nat)
    (calls : List Source.Decl) (after : Source.EMState E Γ)
    (evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
      (locals, state.2) = (.ok false, after)) :
    Traversal.Leaf G (Program.legacy G.prog) plan
      (Traversal.Config.of (n + 1) (.items F known path calls nps ph
        (recursiveGuardPrefix (entry :: guards) rest) locals) state)
      ⟨Γ, Traversal.point G plan F known nps ph path calls
        (.items ⟨entry.1, entry.2⟩ (recursiveGuardPrefix guards rest)), (locals, state.2), after⟩ := by
  apply Traversal.Leaf.items
  rw [recursive_guard_legacy]
  exact congrArg AM.inject evaluated

/-- Exact receipt linkage along the shared guard prefix. Each accepted step
records actual evaluation; the leaf retains the typed remaining annotation,
full metadata and both local/global states. The two paths advance differently. -/
inductive PrefixReceiptLink {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (nps : Nat) (ph : Option (Continuation E)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (rest : Source.RItems E R M k Γ Δ) (calls : List Source.Decl) :
    Nat → List (String × Source.RExpr E Γ .bool) → Source.Locals E.layout Γ → Source.St E →
      List Nat → List Nat → LoopExhaustionReference.Refusal E →
      Source.AssumptionV2.Refusal E → Prop where
  | here (n entry guards locals state after recursivePath segmentPath)
      (evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state) = (.ok false, after)) :
      PrefixReceiptLink G F nps ph plan known rest calls (n + 1) (entry :: guards)
        locals state recursivePath segmentPath
        ⟨Γ, ⟨segmentPath, entry.1⟩, entry.2, G, F, n, plan, known, (locals, state), after, evaluated⟩
        ⟨Γ, Traversal.point G plan F known nps ph recursivePath calls
          (.items ⟨entry.1, entry.2⟩ (recursiveGuardPrefix guards rest)), (locals, state), after⟩
  | next {n entry guards locals state after recursivePath segmentPath segment recursive}
      (evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state) = (.ok true, after))
      (tail : PrefixReceiptLink G F nps ph plan known rest calls n guards after.1 after.2
        (recursivePath ++ [1]) (segmentPath ++ [0]) segment recursive) :
      PrefixReceiptLink G F nps ph plan known rest calls (n + 1) (entry :: guards)
        locals state recursivePath segmentPath segment recursive

/-- Linked receipts are one receipt read through two interfaces: the same typed
guard, local and global states before and after, global context, frame, plan
and calldata knowledge. The recursive receipt adds the modifier depth, the
erased placeholder and the callback chain of its site. Both origin paths and
the stored guard fuel are fixed by the number of accepted guards. -/
theorem PrefixReceiptLink.exact {E R M k Γ Δ} {G : Source.Glob E} {F : Source.Fr} {nps : Nat}
    {ph : Option (Continuation E)} {plan : Source.FailureExecution.RuntimePlan} {known : Bool}
    {rest : Source.RItems E R M k Γ Δ} {calls : List Source.Decl} {n : Nat}
    {guards : List (String × Source.RExpr E Γ .bool)} {locals : Source.Locals E.layout Γ}
    {state : Source.St E} {recursivePath segmentPath : List Nat}
    {segment : LoopExhaustionReference.Refusal E} {recursive : Source.AssumptionV2.Refusal E}
    (link : PrefixReceiptLink G F nps ph plan known rest calls n guards locals state
      recursivePath segmentPath segment recursive) :
    ∃ depth, segment.horizon + depth + 1 = n ∧
      segment.origin.path = segmentPath ++ List.replicate depth 0 ∧
      recursive.point.path = recursivePath ++ List.replicate depth 1 ∧
      segment.origin.label = recursive.point.site.guard.label ∧
      (⟨segment.ctx, segment.guard, segment.before, segment.after⟩ :
        Σ ctx, Source.RExpr E ctx .bool × Source.EMState E ctx × Source.EMState E ctx) =
        ⟨recursive.ctx, recursive.point.site.guard.expression, recursive.before, recursive.after⟩ ∧
      segment.glob = recursive.point.global ∧ segment.frame = recursive.point.frame ∧
      segment.plan = recursive.point.plan ∧
      segment.calldataKnown = recursive.point.calldataKnown ∧
      recursive.point.global = G ∧ recursive.point.frame = F ∧ recursive.point.plan = plan ∧
      recursive.point.calldataKnown = known ∧ recursive.point.nps = nps ∧
      recursive.point.placeholder = ph.map Continuation.erase ∧
      recursive.point.calls = calls := by
  induction link with
  | here n entry guards locals state after recursivePath segmentPath evaluated =>
    exact ⟨0, rfl, by simp, by simp [Traversal.point], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  | next evaluated tail ih =>
    obtain ⟨depth, fuel, segmentOrigin, recursiveOrigin, facts⟩ := ih
    refine ⟨depth + 1, by omega, ?_, ?_, facts⟩
    · rw [segmentOrigin]
      simp [List.replicate_succ]
    · rw [recursiveOrigin]
      simp [List.replicate_succ]

/-- Every actual segment-prefix refusal has an exact recursive refusal with the
same complete outer state and a typed, stateful receipt linkage. No matching
hypothesis is assumed, and arbitrary retained continuations are allowed. -/
theorem guardPrefix_refusal_link {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Continuation E)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (recursivePath segmentPath : List Nat)
    (calls : List Source.Decl) (segment : LoopExhaustionReference.Refusal E) (after)
    (refused : LoopExhaustionReference.run G F n nps (ph.map Continuation.erase)
      (guardPrefix guards (.legacy rest)) locals state plan known segmentPath =
        (.error (.refused segment), after)) :
    ∃ recursive, ((family G (Program.legacy G.prog) plan n).items F known recursivePath calls nps ph
      (recursiveGuardPrefix guards rest) locals).run state = (.error (.refused recursive), after) ∧
      PrefixReceiptLink G F nps ph plan known rest calls n guards locals state.2
        recursivePath segmentPath segment recursive := by
  induction guards generalizing n locals state recursivePath segmentPath with
  | nil =>
    cases legacy : (Source.execItems G F n nps (ph.map Continuation.erase) rest locals plan
        known).run state with
    | mk outcome finalState =>
      cases outcome <;> simp only [guardPrefix, List.foldr_nil, LoopExhaustionReference.run,
        legacy, LoopExhaustionReference.inject, LoopExhaustionReference.liftResult] at refused <;>
        cases refused
  | cons entry guards ih =>
    cases n with
    | zero => cases refused
    | succ n =>
      change LoopExhaustionReference.run G F (n + 1) nps (ph.map Continuation.erase)
        (.assume entry.1 entry.2 (guardPrefix guards (.legacy rest))) locals state plan known
        segmentPath = _ at refused
      cases evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state.2) with
      | mk outcome next =>
        cases outcome with
        | error why =>
          rw [LoopExhaustionReference.assume_failure G F n nps _ _ _ _ _ _ _ _ _ why next
            evaluated] at refused
          cases refused
        | ok accepted =>
          cases accepted with
          | false =>
            rw [LoopExhaustionReference.assume_false G F n nps _ _ _ _ _ _ _ _ _ next
              evaluated] at refused
            cases refused
            refine ⟨_, ?_, PrefixReceiptLink.here n entry guards locals state.2 next
              recursivePath segmentPath evaluated⟩
            rw [recursive_guardPrefix_step, evaluated]
          | true =>
            rw [LoopExhaustionReference.assume_true G F n nps _ _ _ _ _ _ _ _ _ next
              evaluated] at refused
            obtain ⟨recursive, execution, linked⟩ := ih n next.1 (state.1, next.2)
              (recursivePath ++ [1]) (segmentPath ++ [0]) refused
            refine ⟨recursive, ?_, PrefixReceiptLink.next evaluated linked⟩
            rw [recursive_guardPrefix_step, evaluated]
            exact execution

/-- Conversely every recursive refusal of the prefix is the segment refusal
with the same outer state and a linked receipt, when the retained continuation
carries no annotation of its own. An annotated continuation can refuse inside
the legacy remainder, where the segment observation has no site. -/
theorem recursive_guardPrefix_refusal_link {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Continuation E)) (clean : Continuation.UnannotatedOption ph)
    (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (recursivePath segmentPath : List Nat)
    (calls : List Source.Decl) (recursive : Source.AssumptionV2.Refusal E) (after)
    (refused : ((family G (Program.legacy G.prog) plan n).items F known recursivePath calls nps ph
      (recursiveGuardPrefix guards rest) locals).run state = (.error (.refused recursive), after)) :
    ∃ segment, LoopExhaustionReference.run G F n nps (ph.map Continuation.erase)
      (guardPrefix guards (.legacy rest)) locals state plan known segmentPath =
        (.error (.refused segment), after) ∧
      PrefixReceiptLink G F nps ph plan known rest calls n guards locals state.2
        recursivePath segmentPath segment recursive := by
  induction guards generalizing n locals state recursivePath segmentPath with
  | nil =>
    have legacy := (family_legacy G (Program.legacy G.prog) (Program.unannotated_legacy G.prog)
      plan n).items F known recursivePath calls nps ph (.legacy rest) clean
      (Items.unannotated_legacy rest) locals
    change ((family G (Program.legacy G.prog) plan n).items F known recursivePath calls nps ph
      (.legacy rest) locals).run state = _ at refused
    rw [legacy, AM.lift_run] at refused
    cases observed : (Source.execItems G F n nps (ph.map Continuation.erase)
        (Items.legacy rest).erase locals plan known).run state with
    | mk outcome finalState =>
      cases outcome <;> simp only [observed, AM.inject] at refused <;> cases refused
  | cons entry guards ih =>
    cases n with
    | zero => cases refused
    | succ n =>
      rw [recursive_guardPrefix_step] at refused
      change ∃ segment, LoopExhaustionReference.run G F (n + 1) nps (ph.map Continuation.erase)
        (.assume entry.1 entry.2 (guardPrefix guards (.legacy rest))) locals state plan known
        segmentPath = _ ∧ _
      cases evaluated : (LoopExhaustionReference.guardRun G F n entry.2 plan known).run
        (locals, state.2) with
      | mk outcome next =>
        rw [evaluated] at refused
        cases outcome with
        | error why => cases refused
        | ok accepted =>
          cases accepted with
          | false =>
            cases refused
            exact ⟨_, LoopExhaustionReference.assume_false G F n nps _ _ _ _ _ _ _ _ _ next
              evaluated, PrefixReceiptLink.here n entry guards locals state.2 next
              recursivePath segmentPath evaluated⟩
          | true =>
            obtain ⟨segment, execution, linked⟩ := ih n next.1 (state.1, next.2)
              (recursivePath ++ [1]) (segmentPath ++ [0]) refused
            refine ⟨segment, ?_, PrefixReceiptLink.next evaluated linked⟩
            rw [LoopExhaustionReference.assume_true G F n nps _ _ _ _ _ _ _ _ _ next evaluated]
            exact execution

/-- The canonical prefix proof already fixes the receipt: an actual segment
refusal has its finite segment trace, the linked recursive refusal with the
same outer post-state, and the recursive creation leaf reached from the root.
Arbitrary retained continuations, plans and calldata knowledge are admitted. -/
theorem guardPrefix_refusal_receipt {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr)
    (n nps : Nat) (ph : Option (Continuation E)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (recursivePath segmentPath : List Nat)
    (calls : List Source.Decl) (segment : LoopExhaustionReference.Refusal E) (after)
    (refused : LoopExhaustionReference.run G F n nps (ph.map Continuation.erase)
      (guardPrefix guards (.legacy rest)) locals state plan known segmentPath =
        (.error (.refused segment), after)) :
    SegmentRefusalTrace G F nps (ph.map Continuation.erase) plan known n
      (guardPrefix guards (.legacy rest)) locals state segmentPath segment after ∧
    ∃ recursive count terminal,
      ((family G (Program.legacy G.prog) plan n).items F known recursivePath calls nps ph
        (recursiveGuardPrefix guards rest) locals).run state = (.error (.refused recursive), after) ∧
      PrefixReceiptLink G F nps ph plan known rest calls n guards locals state.2
        recursivePath segmentPath segment recursive ∧
      RefusalPath G (Program.legacy G.prog) plan (AggregateEdge G (Program.legacy G.prog) plan)
        recursive count (Config.of n (.items F known recursivePath calls nps ph
          (recursiveGuardPrefix guards rest) locals) state) terminal ∧
      Leaf G (Program.legacy G.prog) plan terminal recursive ∧
      count + terminal.fuel = n := by
  refine ⟨segmentRefusalTrace_complete _ n locals state segmentPath segment after refused, ?_⟩
  obtain ⟨recursive, execution, linked⟩ := guardPrefix_refusal_link G F n nps ph plan known
    guards rest locals state recursivePath segmentPath calls segment after refused
  obtain ⟨count, terminal, path, leaf, _, fuel⟩ := refusal_receipt
    (Config.of n (.items F known recursivePath calls nps ph
      (recursiveGuardPrefix guards rest) locals) state) recursive (congrArg Prod.fst execution)
  exact ⟨recursive, count, terminal, execution, linked, path, leaf, fuel⟩

/-- A segment trace of the prefix is observed by the recursive family as the
linked refusal: `SegmentRefusalTrace.sound` supplies the actual execution, so
the recursive result is that refusal and not a timeout. -/
theorem segmentTrace_recursive_refusal {E R M k Γ Δ} {G : Source.Glob E} {F : Source.Fr}
    {n nps : Nat} (ph : Option (Continuation E)) {plan : Source.FailureExecution.RuntimePlan}
    {known : Bool} {guards : List (String × Source.RExpr E Γ .bool)}
    {rest : Source.RItems E R M k Γ Δ} {locals : Source.Locals E.layout Γ}
    {state : Source.Locals E.layout [] × Source.St E} (recursivePath : List Nat)
    {segmentPath : List Nat} (calls : List Source.Decl)
    {segment : LoopExhaustionReference.Refusal E} {after}
    (trace : SegmentRefusalTrace G F nps (ph.map Continuation.erase) plan known n
      (guardPrefix guards (.legacy rest)) locals state segmentPath segment after) :
    ∃ recursive,
      ((family G (Program.legacy G.prog) plan n).items F known recursivePath calls nps ph
        (recursiveGuardPrefix guards rest) locals).run state = (.error (.refused recursive), after) ∧
      PrefixReceiptLink G F nps ph plan known rest calls n guards locals state.2
        recursivePath segmentPath segment recursive :=
  guardPrefix_refusal_link G F n nps ph plan known guards rest locals state recursivePath
    segmentPath calls segment after trace.sound

end Prefix

/-! The annotation-input boundary restricted to the canonical prefix shape. -/
section Boundary

open AnnotationInputProposal

/-- The annotated input whose items are a guard prefix before legacy code. -/
def prefixInput (s : SourceProgram) (guards : List (String × Source.RExpr s.env s.before .bool)) :
    Input :=
  ⟨s.env, s.returns, s.modifier, s.control, s.before, s.after, guardPrefix guards (.legacy s.items)⟩

/-- The recursive decoration of the same input and the same execution inputs.
Every retained continuation erasing to the supplied placeholder is admitted. -/
def prefixDecoration (s : SourceProgram) (guards : List (String × Source.RExpr s.env s.before .bool))
    (e : Env (prefixInput s guards)) (ph : Option (Continuation s.env))
    (erased : ph.map Continuation.erase = e.placeholder) :
    LoopExhaustionReference.Recursive.Decoration (prefixInput s guards).erase e where
  items := recursiveGuardPrefix guards s.items
  items_erase := (recursiveGuardPrefix_erase guards s.items).trans
    (guardPrefix_erase guards (.legacy s.items)).symm
  program := .legacy e.glob.prog
  placeholder := ph
  placeholder_erase := erased

/-- At the actual Input/Env boundary a prefix refusal is observed by both
interfaces at the same horizon with the same outer post-state. The segment
receipt names its exact annotation (`execute_refusal_annotation`) and has its
segment trace (`execute_refusal_iff_segmentTrace`); the recursive receipt is
linked to it and is the receipt of the reached recursive creation leaf. -/
theorem prefix_execute_refusal_receipt (s : SourceProgram)
    (guards : List (String × Source.RExpr s.env s.before .bool))
    (e : Env (prefixInput s guards)) (ph : Option (Continuation s.env))
    (erased : ph.map Continuation.erase = e.placeholder) (n : Nat)
    (segment : LoopExhaustionReference.Refusal s.env)
    (after : Source.Locals s.env.layout [] × Source.St s.env)
    (refused : execute (prefixInput s guards) e n = (.error (.refused segment), after)) :
    segmentAnnotationAt (prefixInput s guards).items segment.origin.path =
      some ⟨segment.ctx, segment.origin.label, segment.guard⟩ ∧
    SegmentRefusalTrace e.glob e.frame e.nps e.placeholder e.plan e.calldataKnown n
      (prefixInput s guards).items e.initial.1 (.nil, e.initial.2) [] segment after ∧
    ∃ recursive count terminal,
      LoopExhaustionReference.Recursive.execute (prefixDecoration s guards e ph erased) n =
        (.error (.refused recursive), after) ∧
      PrefixReceiptLink e.glob e.frame e.nps ph e.plan e.calldataKnown s.items [] n guards
        e.initial.1 e.initial.2 [] [] segment recursive ∧
      RefusalPath e.glob (Program.legacy e.glob.prog) e.plan
        (AggregateEdge e.glob (Program.legacy e.glob.prog) e.plan) recursive count
        (LoopExhaustionReference.Recursive.root (prefixDecoration s guards e ph erased) n) terminal ∧
      Leaf e.glob (Program.legacy e.glob.prog) e.plan terminal recursive ∧
      count + terminal.fuel = n := by
  refine ⟨execute_refusal_annotation (prefixInput s guards) e n segment after refused,
    (execute_refusal_iff_segmentTrace (prefixInput s guards) e n segment after).mp refused, ?_⟩
  have run : LoopExhaustionReference.run e.glob e.frame n e.nps (ph.map Continuation.erase)
      (guardPrefix guards (.legacy s.items)) e.initial.1 (.nil, e.initial.2) e.plan
      e.calldataKnown [] = (.error (.refused segment), after) := by
    rw [erased]
    exact refused
  exact (guardPrefix_refusal_receipt e.glob e.frame n e.nps ph e.plan e.calldataKnown guards
    s.items e.initial.1 (.nil, e.initial.2) [] [] [] segment after run).2

/-- The converse at the boundary: a refusal of the recursive observation of a
prefix input, under a continuation without annotations, is the segment
observation's refusal at the same horizon, with a linked receipt. -/
theorem prefix_execute_recursive_refusal (s : SourceProgram)
    (guards : List (String × Source.RExpr s.env s.before .bool))
    (e : Env (prefixInput s guards)) (ph : Option (Continuation s.env))
    (erased : ph.map Continuation.erase = e.placeholder)
    (clean : Continuation.UnannotatedOption ph) (n : Nat)
    (recursive : Source.AssumptionV2.Refusal s.env)
    (after : Source.Locals s.env.layout [] × Source.St s.env)
    (refused : LoopExhaustionReference.Recursive.execute (prefixDecoration s guards e ph erased) n =
      (.error (.refused recursive), after)) :
    ∃ segment, execute (prefixInput s guards) e n = (.error (.refused segment), after) ∧
      PrefixReceiptLink e.glob e.frame e.nps ph e.plan e.calldataKnown s.items [] n guards
        e.initial.1 e.initial.2 [] [] segment recursive := by
  obtain ⟨segment, run, linked⟩ := recursive_guardPrefix_refusal_link e.glob e.frame n e.nps ph
    clean e.plan e.calldataKnown guards s.items e.initial.1 (.nil, e.initial.2) [] [] []
    recursive after refused
  refine ⟨segment, ?_, linked⟩
  rw [erased] at run
  exact run

end Boundary

end Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceipt
