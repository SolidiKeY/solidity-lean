import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Source.ExecutionObservation
import Solidity.Source.AssumptionV2.Stability
import Solidity.Source.AssumptionV2.AggregateTraversal

/-! H4019 additive Source assumption reference for Solidity.Goals.lowerLoopsCorrect.
Legacy programs embed at the same horizon with their complete results unchanged.
New assumption nodes evaluate actual typed Source guards; a false guard records
its source origin and full before/after state. No target execution is inspected.
The annotation is NEW input, not recoverable by erasing it into SourceProgram.
This does not bind the canonical goal or change frozen V2. -/
namespace Solidity.Correctness.Lowering.Total.LoopExhaustionReference

open Solidity.Roadmap
/-- A reached annotation occurrence. The interpreter computes the structural
path; the optional human-readable label is not evidence that it was reached. -/
structure Origin where
  path : List Nat
  label : String
  deriving DecidableEq, Repr
/-- Boolean observation using only the actual Source evaluator and value rules. -/
def guardRun {E Γ} (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (guard : Source.RExpr E Γ .bool) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) : Source.EM E Γ Bool := do
  let value ← Source.getV (← Source.evalE G F n guard plan known)
  match value with | .bool b => pure b
/-- Literal assumptions use the Source Boolean rule with arbitrary plan and calldata knowledge. -/
theorem guardRun_bool {E Γ} (G : Source.Glob E) (F : Source.Fr) (b : Bool)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (initial : Source.EMState E Γ) :
    (guardRun G F 1 (.bool b) plan known).run initial = (.ok b, initial) := by
  cases known <;> rfl
/-- A checked receipt of a Source-side assumption refusal, including local
mutations made by the guard and the complete Source state on both sides. -/
structure Refusal (E : Source.Env) where
  ctx : Source.RCtx
  origin : Origin
  guard : Source.RExpr E ctx .bool
  glob : Source.Glob E
  frame : Source.Fr
  horizon : Nat
  plan : Source.FailureExecution.RuntimePlan
  calldataKnown : Bool
  before : Source.EMState E ctx
  after : Source.EMState E ctx
  refused : (guardRun glob frame horizon guard plan calldataKnown).run before = (.ok false, after)
/-- Ordinary Source failures remain intact. Exhaustion is a new, explicit
assumption refusal, not a reinterpretation of any existing Source halt. -/
inductive Halt (E : Source.Env) where
  | source : Source.Halt → Halt E
  | refused : Refusal E → Halt E
abbrev Result (E : Source.Env) (Γ Δ : Source.RCtx) :=
  Except (Halt E) (Source.Out E.layout Γ Δ) × (Source.Locals E.layout [] × Source.St E)
def liftResult {E α} : Source.R α → Except (Halt E) α
  | .ok value => .ok value
  | .error why => .error (.source why)
def inject {E Γ Δ} (r : Source.R (Source.Out E.layout Γ Δ) ×
    (Source.Locals E.layout [] × Source.St E)) : Result E Γ Δ := ⟨liftResult r.1, r.2⟩
/-- Partial compatibility projection: all old results, including timeout and
stuck with their complete states, survive; new refusal has no old halt tag. -/
def forget {E Γ Δ} (r : Result E Γ Δ) :
    Option (Source.R (Source.Out E.layout Γ Δ) × (Source.Locals E.layout [] × Source.St E)) :=
  match r.1 with
  | .ok value => some (.ok value, r.2)
  | .error (.source why) => some (.error why, r.2)
  | .error (.refused _) => none
theorem forget_inject {E Γ Δ} (r : Source.R (Source.Out E.layout Γ Δ) ×
    (Source.Locals E.layout [] × Source.St E)) : forget (inject r) = some r := by
  rcases r with ⟨r, state⟩
  cases r <;> rfl
/-- Additional typed Source syntax. Every old item list is admitted without
inspection or restriction. Assumptions can occur between legacy segments;
this does not instrument the interior of an opaque legacy loop or callee. -/
inductive Items (E : Source.Env) (R : List Source.STy) (M : Bool) (k : Source.SCtx) :
    Source.RCtx → Source.RCtx → Type where
  | legacy {Γ Δ} : Source.RItems E R M k Γ Δ → Items E R M k Γ Δ
  | assume {Γ Δ} : String → Source.RExpr E Γ .bool → Items E R M k Γ Δ → Items E R M k Γ Δ
  | thenLegacy {Γ Θ Δ} : Source.RItems E R M k Γ Θ → Items E R M k Θ Δ → Items E R M k Γ Δ
private def append {E R M k Γ Θ Δ} (a : Source.RItems E R M k Γ Θ)
    (b : Source.RItems E R M k Θ Δ) : Source.RItems E R M k Γ Δ :=
  match a with
  | .nil => b
  | .stmt s rest => .stmt s (append rest b)
  | .unchecked inner rest => .unchecked inner (append rest b)
/-- Syntactic erasure only. It is not a semantics-preserving map for new
assumptions: a false assumption can stop an otherwise completing program. -/
def Items.erase {E R M k Γ Δ} : Items E R M k Γ Δ → Source.RItems E R M k Γ Δ
  | .legacy code => code
  | .assume _ _ rest => rest.erase
  | .thenLegacy code rest => append code rest.erase
/-- Source-only execution. Guard failure propagates unchanged; false yields a
checked refusal; true continues with the actual updated locals and state.
Abrupt legacy exits skip the continuation, just as Source.execItems does. -/
def run {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph E)) (code : Items E R M k Γ Δ)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (path : List Nat := []) : Result E Γ Δ :=
  match code with
  | .legacy items => inject ((Source.execItems G F n nps ph items locals plan known).run state)
  | .assume label guard rest =>
    match n with
    | 0 => inject (.error .timeout, state)
    | fuel + 1 =>
      match h : (guardRun G F fuel guard plan known).run (locals, state.2) with
      | (.error why, (_, after)) => inject (.error why, (state.1, after))
      | (.ok false, (next, after)) =>
        let receipt : Refusal E := ⟨Γ, ⟨path, label⟩, guard, G, F, fuel, plan, known,
          (locals, state.2), (next, after), h⟩
        (.error (.refused receipt), (state.1, after))
      | (.ok true, (next, after)) =>
        run G F fuel nps ph rest next (state.1, after) plan known (path ++ [0])
  | .thenLegacy first rest =>
    match n with
    | 0 => inject (.error .timeout, state)
    | fuel + 1 =>
      match (Source.execItems G F fuel nps ph first locals plan known).run state with
      | (.error why, after) => inject (.error why, after)
      | (.ok (.brk next), after) => (.ok (.brk next), after)
      | (.ok (.cont next), after) => (.ok (.cont next), after)
      | (.ok (.ret next), after) => (.ok (.ret next), after)
      | (.ok (.normal next), after) =>
        let (result, finalState) := run G F fuel nps ph rest next after plan known (path ++ [1])
        match result with
        | .error why => (.error why, finalState)
        | .ok out => (liftResult (out.up Γ), finalState)
termination_by structural code
section Rules
variable {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr) (fuel nps : Nat)
  (ph : Option (Source.Ph E)) (label : String) (guard : Source.RExpr E Γ .bool)
  (rest : Items E R M k Γ Δ) (locals : Source.Locals E.layout Γ)
  (state : Source.Locals E.layout [] × Source.St E)
  (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (path : List Nat)
/-- The false rule derives exhaustion only from a successfully evaluated false
Source guard; it retains the actual guard post-state and the computed origin. -/
theorem assume_false (after : Source.EMState E Γ)
    (h : (guardRun G F fuel guard plan known).run (locals, state.2) = (.ok false, after)) :
    run G F (fuel + 1) nps ph (.assume label guard rest) locals state plan known path =
      (.error (.refused ⟨Γ, ⟨path, label⟩, guard, G, F, fuel, plan, known,
        (locals, state.2), after, h⟩), (state.1, after.2)) := by
  cases after
  simp only [run]
  split <;> rename_i eq <;> rw [h] at eq <;> cases eq <;> rfl
/-- The true rule threads both the actual locals and the complete Source state. -/
theorem assume_true (after : Source.EMState E Γ)
    (h : (guardRun G F fuel guard plan known).run (locals, state.2) = (.ok true, after)) :
    run G F (fuel + 1) nps ph (.assume label guard rest) locals state plan known path =
      run G F fuel nps ph rest after.1 (state.1, after.2) plan known (path ++ [0]) := by
  cases after
  simp only [run]
  split <;> rename_i eq <;> rw [h] at eq <;> cases eq <;> rfl
/-- A failing guard keeps every Source halt and outer/global failed state, as EM.sub does. -/
theorem assume_failure (why : Source.Halt) (after : Source.EMState E Γ)
    (h : (guardRun G F fuel guard plan known).run (locals, state.2) = (.error why, after)) :
    run G F (fuel + 1) nps ph (.assume label guard rest) locals state plan known path =
      inject (.error why, (state.1, after.2)) := by
  cases after
  simp only [run]
  split <;> rename_i eq <;> rw [h] at eq <;> cases eq <;> rfl
end Rules
/-- The extension retains all original program indices; erasure supplies the
exact SourceProgram against which the complete SourceExecution is typed. -/
structure Program where
  env : Source.Env
  returns : List Source.STy
  modifier : Bool
  control : Source.SCtx
  before : Source.RCtx
  after : Source.RCtx
  items : Items env returns modifier control before after
def Program.erase (p : Program) : SourceProgram :=
  ⟨p.env, p.returns, p.modifier, p.control, p.before, p.after, p.items.erase⟩
def Program.ofSource (s : SourceProgram) : Program :=
  ⟨s.env, s.returns, s.modifier, s.control, s.before, s.after, .legacy s.items⟩
/-- Add an explicit Source assumption before a program; no input is excluded. -/
def Program.assume (p : Program) (label : String) (guard : Source.RExpr p.env p.before .bool) : Program :=
  { p with items := .assume label guard p.items }
def execute (p : Program) (e : SourceExecution p.erase) (n : Nat) : Result p.env p.before p.after :=
  run e.glob e.frame n e.nps e.placeholder p.items e.initial.1 (.nil, e.initial.2) e.plan e.calldataKnown
/-- Full legacy embedding: same horizon and EVERY Source input field. -/
theorem execute_ofSource (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    execute (Program.ofSource s) e n = inject (e.result n) := rfl
/-- Compatibility preserves the complete successful OR failed legacy result,
not just its terminal category; this has no admission or termination premise. -/
theorem legacy_compatibility (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    forget (execute (Program.ofSource s) e n) = some (e.result n) := forget_inject _
def Exhausted {E Γ Δ} (r : Result E Γ Δ) : Prop := ∃ receipt, r.1 = .error (.refused receipt)
def TimedOut {E Γ Δ} (r : Result E Γ Δ) : Prop := r.1 = .error (.source .timeout)
/-- Every actual exhaustion result carries a checked Source guard refusal. -/
theorem exhaustion_receipt {E Γ Δ} {r : Result E Γ Δ} (h : Exhausted r) :
    ∃ receipt : Refusal E, r.1 = .error (.refused receipt) ∧
      (guardRun receipt.glob receipt.frame receipt.horizon receipt.guard receipt.plan
        receipt.calldataKnown).run receipt.before = (.ok false, receipt.after) := by
  obtain ⟨receipt, hr⟩ := h
  exact ⟨receipt, hr, receipt.refused⟩
/-- Timeout, stuck, revert and panic-encoded revert are never exhaustion. -/
theorem source_failure_not_exhausted {E Γ Δ} (why : Source.Halt)
    (state : Source.Locals E.layout [] × Source.St E) :
    ¬ Exhausted (inject (Γ := Γ) (Δ := Δ) (.error why, state)) := by
  rintro ⟨receipt, h⟩
  cases h
/-- An all-timeout family cannot contain finite assumption exhaustion. This
makes no identification of evaluator noncompletion with EVM divergence. -/
theorem all_timeout_not_exhausted {E Γ Δ} (family : Nat → Result E Γ Δ)
    (unresolved : ∀ n, TimedOut (family n)) (n : Nat) : ¬ Exhausted (family n) := by
  have eq : family n = inject (.error .timeout, (family n).2) := Prod.ext (unresolved n) rfl
  rw [eq]
  exact source_failure_not_exhausted _ _
/-- Fuel-independent refusal observation. The path identifies the typed guard;
both complete local/global states are kept. Raw receipts retain fuel and proof. -/
abbrev RefusalState (E : Source.Env) := Σ ctx, Origin × Source.RExpr E ctx .bool ×
  Source.Glob E × Source.Fr × Source.FailureExecution.RuntimePlan × Bool × Source.EMState E ctx × Source.EMState E ctx
def snapshot {E Γ Δ} (r : Result E Γ Δ) :
    Except (Source.Halt ⊕ RefusalState E) (Source.Out E.layout Γ Δ) ×
      (Source.Locals E.layout [] × Source.St E) :=
  (match r.1 with
   | .ok o => .ok o
   | .error (.source h) => .error (.inl h)
   | .error (.refused q) => .error (.inr ⟨q.ctx, q.origin, q.guard, q.glob, q.frame, q.plan, q.calldataKnown, q.before, q.after⟩), r.2)
private theorem guard_below {E Γ} (G : Source.Glob E) (F : Source.Fr)
    (guard : Source.RExpr E Γ .bool) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    {n m : Nat} (le : n ≤ m) :
    Source.Below (guardRun G F n guard plan known) (guardRun G F m guard plan known) := by
  apply Source.Below.mono (fun fuel => ?_) le
  unfold guardRun
  apply Source.Below.bind_left
  cases plan with
  | none => exact (Source.belowAtKnown G fuel).evalE known F guard
  | some points => exact (Source.FailureExecution.PlannedBelow.belowAtKnown G points fuel).evalE known F guard
/-- Horizon growth preserves every non-timeout semantic result, including
refusal origins and full states. No plan or calldata admission premise is used. -/
theorem run_below {E R M k Γ Δ} (G : Source.Glob E) (F : Source.Fr) (n m nps : Nat)
    (ph : Option (Source.Ph E)) (code : Items E R M k Γ Δ)
    (locals : Source.Locals E.layout Γ) (state : Source.Locals E.layout [] × Source.St E)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) (le : n ≤ m) :
    TimedOut (run G F n nps ph code locals state plan known path) ∨
    snapshot (run G F n nps ph code locals state plan known path) =
      snapshot (run G F m nps ph code locals state plan known path) := by
  induction code generalizing n m state path with
  | legacy items =>
    have hb := Source.Below.mono (f := fun fuel => Source.execItems G F fuel nps ph items locals plan known)
      (fun fuel => by cases plan with
       | none => exact (Source.belowAtKnown G fuel).execItems known F nps ph items locals
       | some points => exact (Source.FailureExecution.PlannedBelow.belowAtKnown G points fuel).execItems known F nps ph items locals) le state
    rcases hb with ht | he
    · left; simp only [run, TimedOut, inject, ht, liftResult]
    · right; simp only [run, he]
  | assume label guard rest ih =>
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        have le' : n ≤ m := Nat.le_of_succ_le_succ le
        rcases guard_below G F guard plan known le' (locals, state.2) with ht | he
        · rcases eq : (guardRun G F n guard plan known).run (locals, state.2) with ⟨r, l, st⟩
          rw [eq] at ht; cases ht
          left; simp only [run]; split <;> rename_i h <;> rw [eq] at h <;> cases h <;> rfl
        · rcases eq : (guardRun G F n guard plan known).run (locals, state.2) with ⟨r, l, st⟩
          have eq' := he.symm.trans eq
          cases r with
          | error why =>
            right; simp only [run]; split <;> rename_i h <;> rw [eq] at h <;> cases h
            split <;> rename_i h <;> rw [eq'] at h <;> cases h <;> rfl
          | ok value =>
            cases value with
            | false =>
              right; simp only [run]; split <;> rename_i h <;> rw [eq] at h <;> cases h
              split <;> rename_i h <;> rw [eq'] at h <;> cases h <;> rfl
            | true =>
              simp only [run]; split <;> rename_i h <;> rw [eq] at h <;> cases h
              split <;> rename_i h <;> rw [eq'] at h <;> cases h
              exact ih n m l (state.1, st) (path ++ [0]) le'
  | thenLegacy first rest ih =>
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        have le' : n ≤ m := Nat.le_of_succ_le_succ le
        have hb := Source.Below.mono (f := fun fuel => Source.execItems G F fuel nps ph first locals plan known)
          (fun fuel => by cases plan with
           | none => exact (Source.belowAtKnown G fuel).execItems known F nps ph first locals
           | some points => exact (Source.FailureExecution.PlannedBelow.belowAtKnown G points fuel).execItems known F nps ph first locals) le' state
        rcases eq : (Source.execItems G F n nps ph first locals plan known).run state with ⟨r, after⟩
        rcases hb with ht | he
        · rw [eq] at ht; cases ht
          exact .inl (by simp only [run, eq, TimedOut, inject, liftResult])
        · have eq' := he.symm.trans eq
          cases r with
          | error why => exact .inr (by simp only [run, eq, eq'])
          | ok out =>
            cases out with
            | brk l | cont l | ret l => exact .inr (by simp only [run, eq, eq'])
            | normal next =>
              have hr := ih n m next after (path ++ [1]) le'
              simp only [run, eq, eq']
              rcases a : run G F n nps ph rest next after plan known (path ++ [1]) with ⟨ra, sa⟩
              rcases b : run G F m nps ph rest next after plan known (path ++ [1]) with ⟨rb, sb⟩
              rw [a, b] at hr
              rcases hr with ht | he
              · left; cases ht; rfl
              · right
                cases ra with
                | error ha =>
                  cases ha <;> cases rb with
                  | error hb => cases hb <;> simp_all [snapshot]
                  | ok ob => simp_all [snapshot]
                | ok oa =>
                  cases rb with
                  | error hb => cases hb <;> simp_all [snapshot]
                  | ok ob => simp_all [snapshot, liftResult]
/-- Ordinary completion or explicit refusal; stuck and timeout have no final.
The separate raw result/snapshot retains every control tag, byte and state. -/
def terminal {E Γ Δ} (r : Result E Γ Δ) : Option (Outcome ⊕ Unit) :=
  match (snapshot r).1 with
  | .ok _ => some (.inl (.success []))
  | .error (.inl (.revert _)) => some (.inl (.revert []))
  | .error (.inl _) => none
  | .error (.inr _) => some (.inr ())

def observe (p : Program) (e : SourceExecution p.erase) (n : Nat) : Prefix Event (Outcome ⊕ Unit) :=
  ⟨[], terminal (execute p e n)⟩
/-- The current-horizon observation is consistent by execution stability,
not by freezing an arbitrary first tag. Every admitted input remains allowed. -/
theorem observe_consistent (p : Program) (e : SourceExecution p.erase) :
    Prefixes.Consistent (observe p e) := by
  intro n m le
  refine ⟨List.prefix_refl _, ?_⟩
  rcases run_below e.glob e.frame n m e.nps e.placeholder p.items e.initial.1
    (.nil, e.initial.2) e.plan e.calldataKnown [] le with ht | he
  · left
    change terminal (run e.glob e.frame n e.nps e.placeholder p.items e.initial.1
      (.nil, e.initial.2) e.plan e.calldataKnown []) = none
    unfold TimedOut at ht
    simp only [terminal, snapshot, ht]
  · right
    unfold observe terminal execute
    rw [he]

/-- The observed exhaustion tag is equivalent to an actual current Source
refusal. Arbitrary receipt values alone do not prove whole-program reachability. -/
theorem observe_exhausted (p : Program) (e : SourceExecution p.erase) (n : Nat) :
    (observe p e n).final = some (.inr ()) ↔ Exhausted (execute p e n) := by
  rcases h : execute p e n with ⟨r, state⟩
  cases r with
  | ok o => simp [observe, h, terminal, snapshot, Exhausted]
  | error why => cases why with
    | source why => cases why <;> simp [observe, h, terminal, snapshot, Exhausted]
    | refused q => simp [observe, h, terminal, snapshot, Exhausted]

/-- The compatibility projection loses exactly the new refusal case, never
an ordinary successful or failed result or its complete state. -/
theorem forget_none_iff_exhausted {E Γ Δ} (r : Result E Γ Δ) :
    forget r = none ↔ Exhausted r := by
  rcases r with ⟨result, state⟩
  cases result with
  | ok value => simp [forget, Exhausted]
  | error why => cases why <;> simp [forget, Exhausted]

/-- Actual refusal persists at every greater horizon for all execution inputs.
This derives from the existing execution stability, with no admission premise. -/
theorem exhausted_mono (p : Program) (e : SourceExecution p.erase) {n m : Nat}
    (le : n ≤ m) (refused : Exhausted (execute p e n)) : Exhausted (execute p e m) := by
  have hn := (observe_exhausted p e n).mpr refused
  rcases observe_consistent p e n m le with ⟨_, timeout | stable⟩
  · simp [hn] at timeout
  · apply (observe_exhausted p e m).mp
    rw [stable]
    exact hn

/-- For this actual execution family a finite refusal is equivalent to refusal
at every sufficiently large horizon; no arbitrary stable family is assumed. -/
theorem eventually_exhausted_iff (p : Program) (e : SourceExecution p.erase) :
    (∃ N, ∀ n, Exhausted (execute p e (n + N))) ↔
      ∃ n, Exhausted (execute p e n) := by
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, by simpa using h 0⟩
  · rintro ⟨N, h⟩
    exact ⟨N, fun n => exhausted_mono p e (by omega) h⟩

/-! Recursive integration is additive: the segment API above remains available
for its existing consumers. This interface executes the complete Source family,
including decorated callees and arbitrary retained modifier continuations. -/
namespace Recursive

open Source.AssumptionV2

/-- The extra Source syntax required to identify an assumption origin. Erasure
keeps the supplied program and execution input; no legacy input is excluded. -/
structure Decoration (s : SourceProgram) (e : SourceExecution s) where
  items : Source.AssumptionV2.Items s.env s.returns s.modifier s.control s.before s.after
  items_erase : items.erase = s.items
  program : Source.AssumptionV2.Program e.glob.prog
  placeholder : Option (Continuation s.env)
  placeholder_erase : placeholder.map Continuation.erase = e.placeholder

/-- Every original placeholder embeds, including ones unrelated to lookup. -/
def Decoration.legacy (s : SourceProgram) (e : SourceExecution s) : Decoration s e where
  items := .legacy s.items
  items_erase := rfl
  program := .legacy e.glob.prog
  placeholder := e.placeholder.map (fun p => Continuation.ofSource p [] [] [])
  placeholder_erase := by cases e.placeholder <;> rfl

/-- The root records the actual typed invocation and complete initial state.
Traversal proves visits from this root. An arbitrary retained continuation may
carry inherited paths/calls; these are context, not proof of earlier entries. -/
def root {s : SourceProgram} {e : SourceExecution s} (d : Decoration s e) (n : Nat) :
    Traversal.Config s.env :=
  Traversal.Config.of n (.items e.frame e.calldataKnown [] [] e.nps d.placeholder
    d.items e.initial.1) (.nil, e.initial.2)

def execute {s : SourceProgram} {e : SourceExecution s} (d : Decoration s e) (n : Nat) :
    Source.AssumptionV2.Result s.env [] (Source.Out s.env.layout s.before s.after) :=
  (root d n).run e.glob d.program e.plan

/-- Same horizon, every original input field, every success/failure and the
complete observed post-state; arbitrary initial placeholders are included. -/
theorem legacy_compatibility (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    AM.forget (execute (Decoration.legacy s e) n) = some (e.result n) :=
  family_items_legacy_forget e.glob e.frame n e.nps e.placeholder e.plan
    e.calldataKnown [] [] [] [] s.items e.initial.1 (.nil, e.initial.2)

def Exhausted {s : SourceProgram} {e : SourceExecution s} (d : Decoration s e) (n : Nat) : Prop :=
  ∃ receipt, (execute d n).1 = .error (.refused receipt)

def TimedOut {s : SourceProgram} {e : SourceExecution s} (d : Decoration s e) (n : Nat) : Prop :=
  (execute d n).1 = .error (.source .timeout)

/-- Exhaustion is precisely a reached creation leaf along actual typed Source
invocations. The concrete edge union covers all 18 invocation families; each
edge preserves this receipt and consumes exactly one unit of horizon. -/
theorem exhausted_iff_trace {s : SourceProgram} {e : SourceExecution s}
    (d : Decoration s e) (n : Nat) : Exhausted d n ↔
    ∃ receipt terminal count, Traversal.Trace e.glob d.program e.plan
      (Traversal.AggregateEdge e.glob d.program e.plan) receipt (root d n) terminal count := by
  constructor
  · rintro ⟨receipt, refused⟩
    obtain ⟨terminal, count, trace⟩ :=
      Traversal.aggregate_trace_complete e.glob d.program e.plan (root d n) receipt refused
    exact ⟨receipt, terminal, count, trace⟩
  · rintro ⟨receipt, terminal, count, trace⟩
    exact ⟨receipt, trace.root_refused⟩

/-- The reached receipt also certifies actual recursive false-guard evaluation,
including guard mutations, runtime plan and calldata knowledge. -/
theorem exhaustion_guard {s : SourceProgram} {e : SourceExecution s}
    (d : Decoration s e) (n : Nat) (receipt : Source.AssumptionV2.Refusal s.env)
    (refused : (execute d n).1 = .error (.refused receipt)) :
    GuardWitness e.glob d.program e.plan receipt :=
  family_items_guard_witness e.glob d.program e.plan n e.frame e.calldataKnown [] []
    e.nps d.placeholder d.items e.initial.1 (.nil, e.initial.2) receipt refused

/-- Only timeout can change as the horizon grows. The equality retains the
entire result, receipt and post-state, not merely a terminal category. -/
theorem execute_below {s : SourceProgram} {e : SourceExecution s}
    (d : Decoration s e) {n m : Nat} (more : n ≤ m) :
    TimedOut d n ∨ execute d n = execute d m :=
  family_items_below e.glob d.program e.plan e.frame e.calldataKnown [] [] e.nps
    d.placeholder d.items e.initial.1 more (.nil, e.initial.2)

/-- The full compatibility projection drops exactly the new refusal case. -/
theorem forget_none_iff_exhausted {s : SourceProgram} {e : SourceExecution s}
    (d : Decoration s e) (n : Nat) : AM.forget (execute d n) = none ↔ Exhausted d n := by
  unfold Exhausted AM.forget
  cases h : (execute d n).1 with
  | ok value => simp
  | error why => cases why <;> simp

/-- Every ordinary Source failure (including panic-encoded revert), as well as
finite timeout, is disjoint from exhaustion. -/
theorem source_failure_not_exhausted {s : SourceProgram} {e : SourceExecution s}
    (d : Decoration s e) (n : Nat) (why : Source.Halt)
    (failed : (execute d n).1 = .error (.source why)) : ¬ Exhausted d n := by
  rintro ⟨receipt, refused⟩
  rw [failed] at refused
  cases refused

/-- An unresolved family of finite timeouts cannot witness exhaustion. This
makes no claim that evaluator noncompletion proves external EVM divergence. -/
theorem all_timeout_not_exhausted {s : SourceProgram} {e : SourceExecution s}
    (d : Decoration s e) (unresolved : ∀ n, TimedOut d n) (n : Nat) : ¬ Exhausted d n :=
  source_failure_not_exhausted d n .timeout (unresolved n)

end Recursive

end Solidity.Correctness.Lowering.Total.LoopExhaustionReference
