import Solidity.Source.AssumptionV2.Syntax
import Solidity.Source.Eval

/-! Refusal-aware execution operations. These operations are not yet a recursive
Source interpreter. In particular, lifting a legacy expression evaluator does
not instrument callees. A refusal value alone is not a reachability witness. -/
namespace Solidity.Source.AssumptionV2

/-- A modifier placeholder retains the exact legacy continuation and its decorated
body. Resumption must use `decorated`, not re-enter the closed legacy evaluator. -/
structure Continuation (E : Env) where
  original : Ph E
  decorated : Body original.body

def Continuation.legacy {E} (original : Ph E) : Continuation E :=
  ⟨original, Body.legacy original.body⟩

theorem Continuation.legacy_original {E} (original : Ph E) :
    (Continuation.legacy original).original = original := rfl

/-- The actual annotated statement or item occurrence, with its typed continuation. -/
inductive Site (E : Env) (Γ : RCtx) where
  | statement {R M k Δ} (guard : Guard E Γ) (next : Stmt E R M k Γ Δ) : Site E Γ
  | items {R M k Δ} (guard : Guard E Γ) (next : Items E R M k Γ Δ) : Site E Γ

def Site.guard {E Γ} : Site E Γ → Guard E Γ
  | .statement guard _ | .items guard _ => guard

/-- Source context at a visit. The interpreter, not a label or the caller of a
reference projection, must compute the structural path and entered declarations. -/
structure Point (E : Env) (Γ : RCtx) where
  site : Site E Γ
  path : List Nat
  calls : List Decl
  global : Glob E
  frame : Fr
  nps : Nat
  placeholder : Option (Ph E)
  plan : FailureExecution.RuntimePlan
  calldataKnown : Bool

abbrev State (E : Env) (Γ : RCtx) := Locals E.layout Γ × St E

/-- Fuel-independent refusal data. Both local/global snapshots are retained,
including mutations performed by the guard. Reachability is an execution claim,
not a consequence of constructing a value of this type. -/
structure Refusal (E : Env) where
  ctx : RCtx
  point : Point E ctx
  before : State E ctx
  after : State E ctx

inductive Halt (E : Env) where
  | source : Solidity.Source.Halt → Halt E
  | refused : Refusal E → Halt E

abbrev Result (E : Env) (Γ : RCtx) (α : Type) := Except (Halt E) α × State E Γ
abbrev AM (E : Env) (Γ : RCtx) := ExceptT (Halt E) (StateM (State E Γ))

namespace AM

variable {E : Env} {Γ Δ : RCtx} {α β : Type}

/-- Retain every original result and the entire state, including timeout/failure state. -/
def inject (r : R α × State E Γ) : Result E Γ α :=
  (match r.1 with | .ok value => .ok value | .error why => .error (.source why), r.2)

def forget (r : Result E Γ α) : Option (R α × State E Γ) :=
  match r.1 with
  | .ok value => some (.ok value, r.2)
  | .error (.source why) => some (.error why, r.2)
  | .error (.refused _) => none

/-- For unchanged atomic Source operations; not a recursive evaluator adapter. -/
def lift (action : Solidity.Source.EM E Γ α) : AM E Γ α :=
  ExceptT.mk fun state => inject (action.run state)

def halt (why : Solidity.Source.Halt) : AM E Γ α := throw (.source why)
def refuse (receipt : Refusal E) : AM E Γ α := throw (.refused receipt)

/-- Enter a typed local scope while retaining refusal data before local unwinding. -/
def sub (locals : Locals E.layout Δ) (action : AM E Δ α) : AM E Γ (α × Locals E.layout Δ) :=
  ExceptT.mk fun (outer, state) =>
    match action.run (locals, state) with
    | (.ok value, (next, after)) => (.ok (value, next), (outer, after))
    | (.error why, (_, after)) => (.error why, (outer, after))

/-- Ordinary Source catch boundaries do not catch assumption refusal. -/
def attempt (action : AM E Γ α) : AM E Γ (Except Solidity.Source.Halt α) :=
  ExceptT.mk fun state =>
    match action.run state with
    | (.ok value, after) => (.ok (.ok value), after)
    | (.error (.source why), after) => (.ok (.error why), after)
    | (.error (.refused receipt), after) => (.error (.refused receipt), after)

/-- A compositional check operation. The recursive interpreter must supply its
actual typed Boolean evaluator. Nested refusals and ordinary errors propagate;
only successful false evaluation constructs a refusal for this site. -/
def check (evaluate : RExpr E Γ .bool → AM E Γ Bool) (point : Point E Γ) : AM E Γ Unit :=
  ExceptT.mk fun before =>
    match (evaluate point.site.guard.expression).run before with
    | (.error why, after) => (.error why, after)
    | (.ok true, after) => (.ok (), after)
    | (.ok false, after) => (.error (.refused ⟨Γ, point, before, after⟩), after)

/-- Full result/state retraction, without a success or termination premise. -/
theorem forget_inject (result : R α × State E Γ) : forget (inject result) = some result :=
  match result with
  | (.ok _, _) => rfl
  | (.error _, _) => rfl

theorem source_ne_refused (why : Solidity.Source.Halt) (receipt : Refusal E) :
    (Halt.source why : Halt E) ≠ .refused receipt := fun h => nomatch h

theorem run_bind (action : AM E Γ α) (next : α → AM E Γ β) (state : State E Γ) :
    (action >>= next).run state = match action.run state with
      | (.ok value, after) => (next value).run after
      | (.error why, after) => (.error why, after) := by
  rw [ExceptT.run_bind]
  change StateT.bind (ExceptT.run action) _ state = _
  simp only [StateT.bind]
  rcases action.run state with ⟨result, after⟩
  cases result <;> rfl

theorem lift_run (action : Solidity.Source.EM E Γ α) (state : State E Γ) :
    (lift action).run state = inject (action.run state) := rfl

theorem lift_pure (value : α) : lift (pure value : Solidity.Source.EM E Γ α) = pure value := rfl

theorem lift_halt (why : Solidity.Source.Halt) :
    lift (Solidity.Source.EM.halt why : Solidity.Source.EM E Γ α) = halt why := rfl

theorem run_attempt (action : AM E Γ α) (state : State E Γ) :
    (attempt action).run state = match action.run state with
      | (.ok value, after) => (.ok (.ok value), after)
      | (.error (.source why), after) => (.ok (.error why), after)
      | (.error (.refused receipt), after) => (.error (.refused receipt), after) := rfl

/-- Exact compatibility of composition, including ordinary failure post-state. -/
theorem lift_bind (action : Solidity.Source.EM E Γ α) (next : α → Solidity.Source.EM E Γ β) :
    lift (action >>= next) = (lift action >>= fun value => lift (next value)) := by
  funext state
  have legacy : (action >>= next).run state = match action.run state with
      | (.ok value, after) => (next value).run after
      | (.error why, after) => (.error why, after) := by
    rw [ExceptT.run_bind]
    change StateT.bind (ExceptT.run action) _ state = _
    simp only [StateT.bind]
    rcases action.run state with ⟨result, after⟩
    cases result <;> rfl
  change (lift (action >>= next)).run state = _
  rw [lift_run, legacy]
  change _ = (lift action >>= fun value => lift (next value)).run state
  rw [run_bind, lift_run]
  rcases action.run state with ⟨result, after⟩
  cases result <;> rfl

theorem lift_sub (locals : Locals E.layout Δ) (action : Solidity.Source.EM E Δ α) :
    lift (Solidity.Source.EM.sub (Γ := Γ) locals action) = sub locals (lift action) := by
  funext state
  rcases state with ⟨outer, global⟩
  simp only [lift, sub, Solidity.Source.EM.sub, ExceptT.run, ExceptT.mk, inject]
  rcases action (locals, global) with ⟨result, next, after⟩
  cases result <;> rfl

theorem lift_attempt (action : Solidity.Source.EM E Γ α) :
    lift (Solidity.Source.EM.attempt action) = attempt (lift action) := by
  funext state
  simp only [lift, attempt, Solidity.Source.EM.attempt, ExceptT.run, ExceptT.mk, inject]
  rcases action state with ⟨result, after⟩
  cases result <;> rfl

/-- Runtime-plan checks precede the additive body in the original order. -/
def preflight (plan : FailureExecution.RuntimePlan) (action : AM E Γ α) : AM E Γ α :=
  match plan with
  | none => action
  | some _ => do lift (FailureExecution.check plan); action

def withLibraryCalldata (known : Bool) (ty : STy) (action : AM E Γ α) : AM E Γ α :=
  Bool.casesOn known
    (if ty.containsCalldata then halt (.stuck "unsupported calldata observation") else action) action

theorem lift_preflight (plan : FailureExecution.RuntimePlan) (action : Solidity.Source.EM E Γ α) :
    lift (FailureExecution.preflight plan action) = preflight plan (lift action) := by
  cases plan with
  | none => rfl
  | some points => exact lift_bind (FailureExecution.check (some points)) (fun _ => action)

theorem lift_withLibraryCalldata (known : Bool) (ty : STy) (action : Solidity.Source.EM E Γ α) :
    lift (Solidity.Source.withLibraryCalldata known ty action) =
      withLibraryCalldata known ty (lift action) := by
  cases known <;> simp only [Solidity.Source.withLibraryCalldata, withLibraryCalldata]
  split <;> rfl

theorem attempt_refused (receipt : Refusal E) (state : State E Γ) :
    (attempt (refuse receipt : AM E Γ α)).run state = (.error (.refused receipt), state) := rfl

theorem run_sub (locals : Locals E.layout Δ) (action : AM E Δ α)
    (outer : Locals E.layout Γ) (state : St E) :
    (sub locals action).run (outer, state) = match action.run (locals, state) with
      | (.ok value, (next, after)) => (.ok (value, next), (outer, after))
      | (.error why, (_, after)) => (.error why, (outer, after)) := rfl

theorem sub_refused (receipt : Refusal E) (locals : Locals E.layout Δ) (state : State E Γ) :
    (sub locals (refuse receipt : AM E Δ α)).run state = (.error (.refused receipt), state) := rfl

section CheckRules
variable (evaluate : RExpr E Γ .bool → AM E Γ Bool) (point : Point E Γ)
  (before after : State E Γ)

theorem check_false
    (evaluation : (evaluate point.site.guard.expression).run before = (.ok false, after)) :
    (check evaluate point).run before =
      (.error (.refused ⟨Γ, point, before, after⟩), after) := by
  simp only [check, ExceptT.run, ExceptT.mk] at *
  rw [evaluation]

theorem check_true
    (evaluation : (evaluate point.site.guard.expression).run before = (.ok true, after)) :
    (check evaluate point).run before = (.ok (), after) := by
  simp only [check, ExceptT.run, ExceptT.mk] at *
  rw [evaluation]

theorem check_error (why : Halt E)
    (evaluation : (evaluate point.site.guard.expression).run before = (.error why, after)) :
    (check evaluate point).run before = (.error why, after) := by
  simp only [check, ExceptT.run, ExceptT.mk] at *
  rw [evaluation]

end CheckRules
end AM

/-- Primitive control only: actual Source assignment mutates the guard local;
refusal retains both snapshots through a catch boundary and local unwinding. -/
example {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"assign-false", .assign (.local .here) (.bool false)⟩
    let point : Point E [.bool] :=
      ⟨.items (R := []) (M := false) (k := .body) guard .nil, [], [], G, F, 0, none, none, true⟩
    let evaluate := fun e => AM.lift (do
      let .bool value ← getV (← evalE G F 3 e)
      pure value)
    let before : State E [.bool] := (.cons (.bool true) .nil, state)
    let after : State E [.bool] := (.cons (.bool false) .nil, state)
    (AM.attempt (AM.sub before.1 (AM.check evaluate point)) : AM E [] _).run (.nil, state) =
      (.error (.refused ⟨[.bool], point, before, after⟩), (.nil, state)) := by
  rfl

end Solidity.Source.AssumptionV2
