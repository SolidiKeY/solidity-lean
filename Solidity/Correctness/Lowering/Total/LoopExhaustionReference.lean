import Solidity.Correctness.Lowering.Total.Contract

/-! H4019 additive Source assumption reference for Solidity.Goals.lowerLoopsCorrect.
Legacy programs embed at the same horizon with their complete results unchanged.
New assumption nodes evaluate actual typed Source guards; a false guard records
its source origin and full before/after state. No target execution is inspected.
The annotation is NEW input, not recoverable by erasing it into SourceProgram.
This does not bind the canonical goal or change frozen V2. -/
namespace Solidity.Correctness.Lowering.Total.LoopExhaustionReference

open Solidity.Roadmap

/-- A terminal result erased by compatibility cannot precede a legacy final.
In particular, terminal exhaustion cannot be inferred merely from a finite
Source timeout when the same complete execution input later completes. -/
theorem projected_terminal_no_later_final {E O L : Type}
    (rich : Nat → Prefix E O) (legacy : Nat → Prefix E L)
    (erase : O → Option L) (consistent : Prefixes.Consistent rich)
    (projection : ∀ k, (legacy k).final = (rich k).final.bind erase)
    {exhausted : O} (erased : erase exhausted = none)
    {n m : Nat} (later : n ≤ m) (terminal : (rich n).final = some exhausted) :
    (legacy m).final = none := by
  have stable : rich m = rich n := (consistent n m later).final_eq terminal
  rw [projection m, stable, terminal]
  exact erased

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

/-- A failing guard keeps every Source halt and failed state, including panic. -/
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
  rintro ⟨receipt, h⟩
  have timeout := unresolved n
  unfold TimedOut at timeout
  rw [h] at timeout
  cases timeout

end Solidity.Correctness.Lowering.Total.LoopExhaustionReference
