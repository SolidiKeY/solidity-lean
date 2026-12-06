import Solidity.Correctness.Lowering.Total.ExecutionObservation
import Solidity.Source.AssumptionV2.Reachability

/-! Recursive refusal receipts of the execution observation. A refusal returned at a horizon is
the receipt created by one actual typed assumption site, reached from the observed root through
evaluator edges that each consume one horizon unit and return the identical receipt. A returned
refusal has a first horizon; below it there are only timeouts, from it on the identical result.
Not proved here: a law deriving a parent's refusal from a refusing child alone (the landed
`RefusalPath` records each parent's own refusal). The segment link covers the canonical guard
prefix before legacy code, with legacy program bodies. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceipt

open Source.AssumptionV2 Source.AssumptionV2.Traversal

/-- The evaluator case a visited configuration belongs to. -/
inductive Origin where
  | expression | statement | item | loopIteration | modifier | enteredCall | dispatchChild
  deriving DecidableEq

/-- A statement invocation is a loop iteration exactly when it runs a loop, decorated or legacy:
`while` and `do` iterate through the statement invocation, `for` also through the loop one. -/
def statementOrigin {E R M k Γ Δ} : Source.AssumptionV2.Stmt E R M k Γ Δ → Origin
  | .whileLoop .. | .doWhile .. | .forLoop ..
  | .legacy (.whileLoop ..) | .legacy (.doWhile ..) | .legacy (.forLoop ..) => .loopIteration
  | _ => .statement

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
  | .expression _ _ _ calls _ | .pair _ _ _ calls _ _ | .args _ _ _ calls _ | .converted _ _ _ calls _
  | .reversed _ _ _ calls _ | .location _ _ _ calls _ | .builtin _ _ _ calls _ _ _ | .pay _ _ _ calls _ _
  | .statement _ _ _ calls _ _ _ _ | .items _ _ _ calls _ _ _ _ | .loop _ _ _ calls _ _ _ _ _ _
  | .modifiers _ _ _ _ _ _ _ _ calls | .internal _ _ _ calls _ _ _ | .library _ _ calls _ _ _
  | .address _ _ calls _ _ _ _ | .entry _ calls _ _ _ _ _ _ _ _ | .environment _ calls _ _
  | .dispatch _ _ calls _ => calls

def origin {E} (config : Config E) : Origin := originOf config.invocation
def calls {E} (config : Config E) : List Source.Decl := callsOf config.invocation

/-- A statement configuration has one of the two statement origins. -/
theorem statement_cases {E R M k Γ Δ} {n : Nat} {F : Source.Fr} {known : Bool} {path : List Nat} {chain :
    List Source.Decl} {nps : Nat} {ph : Option (Continuation E)} {s : Source.AssumptionV2.Stmt E R M k Γ Δ}
    {locals : Source.Locals E.layout Γ} {before : Source.AssumptionV2.State E []} {o : Origin} (kind :
    origin (Config.of n (.statement F known path chain nps ph s locals) before) = o) : o = .loopIteration ∨
    o = .statement := by
  subst kind
  cases s with
  | legacy inner => cases inner <;> first | exact .inl rfl | exact .inr rfl
  | _ => first | exact .inl rfl | exact .inr rfl

/-- The receipt data an assumption site creates, as a function of the actual invocation: every
execution input of the site and the local and global state its guard starts from. -/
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

/-- A creation leaf fixes the whole receipt: the guard evaluates to false at the predecessor
fuel from the receipt's `before` to its `after` state, with the actual site's inputs. -/
theorem leaf_exact {terminal : Config E} {receipt : Refusal E} (leaf : Leaf G program plan terminal receipt)
    : ∃ fuel, terminal.fuel = fuel + 1 ∧ creation G plan terminal = some ⟨receipt.ctx, receipt.point,
    receipt.before⟩ ∧ (origin terminal = .item ∨ origin terminal = .statement) ∧ calls terminal =
    receipt.point.calls ∧ receipt.point.global = G ∧ receipt.point.plan = plan ∧ receipt.before.2 =
    terminal.before.2 ∧ (((family G program plan fuel).blockCalls receipt.point.calldataKnown).boolean
    receipt.point.frame (receipt.point.path ++ [0]) receipt.point.calls
    receipt.point.site.guard.expression).run receipt.before = (.ok false, receipt.after) ∧ terminal.run G
    program plan = (.error (.refused receipt), (terminal.before.1, receipt.after.2)) := by
  have run := leaf.run_eq
  cases leaf with
  | items n F known path calls nps ph guard next locals before after evaluation =>
    exact ⟨n, rfl, rfl, .inl rfl, rfl, rfl, rfl, rfl, evaluation, run⟩
  | statement n F known path calls nps ph guard next locals before after evaluation =>
    exact ⟨n, rfl, rfl, .inr rfl, rfl, rfl, rfl, rfl, evaluation, run⟩

/-- A visited configuration that is not a statement or item is never the creating site: it is
left through an actual evaluator edge to a child at predecessor fuel refusing the receipt. -/
theorem descend {receipt : Refusal E} {count : Nat} {site terminal : Config E} (path : RefusalPath G program
    plan (AggregateEdge G program plan) receipt count site terminal) (leaf : Leaf G program plan terminal
    receipt) (recursive : origin site ≠ .item ∧ origin site ≠ .statement) : ∃ child rest, count = rest + 1 ∧
    AggregateEdge G program plan site child ∧ child.fuel + 1 = site.fuel ∧ child.Refused G program plan
    receipt ∧ RefusalPath G program plan (AggregateEdge G program plan) receipt rest child terminal := by
  cases path with
  | nil _ refused =>
    obtain ⟨_, _, _, kind, _⟩ := leaf_exact leaf
    exact (kind.elim recursive.1 recursive.2).elim
  | @cons rest _ child _ refused selected later =>
    exact ⟨child, rest, rfl, selected, Reachability.CompleteEdge.fuel selected,
      later.root_refused, later⟩

/-- The edge leaving a recursive site belongs to that site's own evaluator case: loop
iteration, modifier, dispatch child, or the entered call's own call family. -/
theorem recursive_edge {parent child : Config E} (edge : AggregateEdge G program plan parent child) :
    (origin parent = .loopIteration → LoopEdge G program plan parent child ∨ StatementEdge G program plan
    parent child) ∧ (origin parent = .modifier → ModifierEdge G program plan parent child) ∧ (origin parent
    = .dispatchChild → DispatchEdge G program parent child) ∧ (origin parent = .enteredCall → InternalEdge G
    program plan parent child ∨ LibraryEdge G program plan parent child ∨ AddressEdge G program plan parent
    child ∨ EntryEdge G program plan parent child ∨ EnvironmentEdge G program plan parent child) := by
  refine ⟨fun kind => ?_, fun kind => ?_, fun kind => ?_, fun kind => ?_⟩ <;>
    (cases edge <;> rename_i selected <;> first
      | exact selected
      | exact .inl selected
      | exact .inr selected
      | exact .inr (.inl selected)
      | exact .inr (.inr (.inl selected))
      | exact .inr (.inr (.inr (.inl selected)))
      | exact .inr (.inr (.inr (.inr selected)))
      | (cases selected <;> first
          | cases kind
          | (rcases statement_cases kind with h | h <;> cases h)))

/-- Every refusal a configuration returns is the receipt of one actual creation site, reached
through typed evaluator edges that each consume one horizon unit, with no admission premise. -/
theorem refusal_receipt (root : Config E) (receipt : Refusal E) (refused : root.Refused G program plan
    receipt) : ∃ count terminal, RefusalPath G program plan (AggregateEdge G program plan) receipt count
    root terminal ∧ Leaf G program plan terminal receipt ∧ count < root.fuel ∧ count + terminal.fuel =
    root.fuel := by
  obtain ⟨count, terminal, path, leaf, bound, fuel, _⟩ :=
    Reachability.reached G program plan root receipt refused
  exact ⟨count, terminal, path, leaf, bound, fuel⟩

end Exact

section Observation

variable {s : SourceProgram} {e : SourceExecution s}

/-- Every refusal the recursive observation returns at horizon `n` carries the receipt of the
actual site that raised it, `count` evaluator steps below the root with `count + terminal.fuel
= n`. `leaf_exact` reads the site's predecessor fuel, inputs and states off the same leaf. -/
theorem execute_refusal_receipt (d : LoopExhaustionReference.Recursive.Decoration s e) (n : Nat)
    (receipt : Refusal s.env)
    (refused : (LoopExhaustionReference.Recursive.execute d n).1 = .error (.refused receipt)) :
    ∃ count terminal,
      RefusalPath e.glob d.program e.plan (AggregateEdge e.glob d.program e.plan) receipt count
        (LoopExhaustionReference.Recursive.root d n) terminal ∧
      Leaf e.glob d.program e.plan terminal receipt ∧ count < n ∧ count + terminal.fuel = n :=
  refusal_receipt (LoopExhaustionReference.Recursive.root d n) receipt refused

/-- A returned refusal is observed as that refusal, never as a timeout, from a first horizon
on: smaller horizons are finite timeouts, later ones return the identical observation. -/
theorem execute_refusal_first (d : LoopExhaustionReference.Recursive.Decoration s e) (n : Nat) (receipt :
    Refusal s.env) (refused : (LoopExhaustionReference.Recursive.execute d n).1 = .error (.refused receipt))
    : ∃ first, 0 < first ∧ first ≤ n ∧ (∀ k, k < first → LoopExhaustionReference.Recursive.TimedOut d k) ∧
    (∀ m, first ≤ m → LoopExhaustionReference.Recursive.execute d m =
    LoopExhaustionReference.Recursive.execute d n) := by
  obtain ⟨first, terminal, count, le, trace, earlier, later⟩ :=
    aggregate_refusal_first e.glob d.program e.plan _ _ n receipt refused
  exact ⟨first, Config.refused_positive e.glob d.program e.plan _ receipt trace.root_refused, le,
    earlier, later⟩

end Observation

/-! The canonical guard prefix: the segment observation and the recursive observation raise
linked receipts. Kept from the rescued prefix proof. -/
section Prefix

open AnnotationInputProposal

/-- The actual closed recursive prefix step, before any refusal projection.
The receipt retains its typed continuation, runtime metadata and both states. -/
theorem recursive_guardPrefix_step {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Continuation E)) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (entry : String × Source.RExpr E Γ .bool) (guards : List (String × Source.RExpr E Γ .bool))
    (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
    (state : Source.Locals E.layout [] × Source.St E) (path : List Nat) (calls : List Source.Decl) :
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

/-- Exact receipt linkage along the shared guard prefix. Each accepted step records actual
evaluation; the leaf retains the typed remaining annotation, metadata and both states. -/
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

/-- Every actual segment-prefix refusal has an exact recursive refusal with the same outer
state and a linked receipt. No matching hypothesis; arbitrary retained continuations. -/
theorem guardPrefix_refusal_link {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat) (ph :
    Option (Continuation E)) (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (guards : List
    (String × Source.RExpr E Γ .bool)) (rest : Source.RItems E R M k Γ Δ) (locals : Source.Locals E.layout
    Γ) (state : Source.Locals E.layout [] × Source.St E) (recursivePath segmentPath : List Nat) (calls :
    List Source.Decl) (segment : LoopExhaustionReference.Refusal E) (after) (refused :
    LoopExhaustionReference.run G F n nps (ph.map Continuation.erase) (guardPrefix guards (.legacy rest))
    locals state plan known segmentPath = (.error (.refused segment), after)) : ∃ recursive, ((family G
    (Program.legacy G.prog) plan n).items F known recursivePath calls nps ph (recursiveGuardPrefix guards
    rest) locals).run state = (.error (.refused recursive), after) ∧ PrefixReceiptLink G F nps ph plan known
    rest calls n guards locals state.2 recursivePath segmentPath segment recursive := by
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

/-- The annotated input whose items are a guard prefix before legacy code. -/
def prefixInput (s : SourceProgram) (guards : List (String × Source.RExpr s.env s.before .bool)) :
    Input :=
  ⟨s.env, s.returns, s.modifier, s.control, s.before, s.after, guardPrefix guards (.legacy s.items)⟩

/-- The recursive decoration of the same input, for any continuation erasing to the placeholder. -/
def prefixDecoration (s : SourceProgram) (guards : List (String × Source.RExpr s.env s.before .bool))
    (e : Env (prefixInput s guards)) (ph : Option (Continuation s.env))
    (erased : ph.map Continuation.erase = e.placeholder) :
    LoopExhaustionReference.Recursive.Decoration (prefixInput s guards).erase e :=
  ⟨recursiveGuardPrefix guards s.items, (recursiveGuardPrefix_erase guards s.items).trans
    (guardPrefix_erase guards (.legacy s.items)).symm, .legacy e.glob.prog, ph, erased⟩

/-- At the Input/Env boundary the canonical prefix proof already fixes the receipt. A segment
trace is the actual segment refusal (`SegmentRefusalTrace.sound`) at its exact annotation
(`execute_refusal_annotation`); the recursive observation refuses at the same horizon with the
same outer post-state and a linked receipt, which is the receipt of a reached creation leaf. -/
theorem prefix_refusal_receipt (s : SourceProgram) (guards : List (String × Source.RExpr s.env s.before
    .bool)) (e : Env (prefixInput s guards)) (ph : Option (Continuation s.env)) (erased : ph.map
    Continuation.erase = e.placeholder) (n : Nat) (segment : LoopExhaustionReference.Refusal s.env) (after :
    Source.Locals s.env.layout [] × Source.St s.env) (trace : SegmentRefusalTrace e.glob e.frame e.nps
    e.placeholder e.plan e.calldataKnown n (prefixInput s guards).items e.initial.1 (.nil, e.initial.2) []
    segment after) : execute (prefixInput s guards) e n = (.error (.refused segment), after) ∧
    segmentAnnotationAt (prefixInput s guards).items segment.origin.path = some ⟨segment.ctx,
    segment.origin.label, segment.guard⟩ ∧ ∃ recursive count terminal,
    LoopExhaustionReference.Recursive.execute (prefixDecoration s guards e ph erased) n = (.error (.refused
    recursive), after) ∧ PrefixReceiptLink e.glob e.frame e.nps ph e.plan e.calldataKnown s.items [] n
    guards e.initial.1 e.initial.2 [] [] segment recursive ∧ RefusalPath e.glob (Program.legacy e.glob.prog)
    e.plan (AggregateEdge e.glob (Program.legacy e.glob.prog) e.plan) recursive count
    (LoopExhaustionReference.Recursive.root (prefixDecoration s guards e ph erased) n) terminal ∧ Leaf
    e.glob (Program.legacy e.glob.prog) e.plan terminal recursive ∧ count + terminal.fuel = n := by
  have refused : execute (prefixInput s guards) e n = (.error (.refused segment), after) :=
    trace.sound
  have run : LoopExhaustionReference.run e.glob e.frame n e.nps (ph.map Continuation.erase)
      (guardPrefix guards (.legacy s.items)) e.initial.1 (.nil, e.initial.2) e.plan
      e.calldataKnown [] = (.error (.refused segment), after) := erased ▸ refused
  obtain ⟨recursive, execution, linked⟩ := guardPrefix_refusal_link e.glob e.frame n e.nps ph
    e.plan e.calldataKnown guards s.items e.initial.1 (.nil, e.initial.2) [] [] [] segment after run
  obtain ⟨count, terminal, path, leaf, _, fuel⟩ := refusal_receipt
    (LoopExhaustionReference.Recursive.root (prefixDecoration s guards e ph erased) n) recursive
    (congrArg Prod.fst execution)
  exact ⟨refused, execute_refusal_annotation (prefixInput s guards) e n segment after refused,
    recursive, count, terminal, execution, linked, path, leaf, fuel⟩

end Prefix

end Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceipt
