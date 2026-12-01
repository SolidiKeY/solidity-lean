import Solidity.Source.AssumptionV2.Syntax
import Solidity.Source.Eval

/-! Refusal-aware execution operations. These operations are not yet a recursive
Source interpreter. In particular, lifting a legacy expression evaluator does
not instrument callees. A refusal value alone is not a reachability witness. -/
namespace Solidity.Source.AssumptionV2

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

section CheckRules
variable (evaluate : RExpr E Γ .bool → AM E Γ Bool) (point : Point E Γ)
  (before after : State E Γ)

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

/-- Whole-result compatibility through composed ordinary failure boundaries,
including arbitrary legacy actions, runtime plans, calldata knowledge and states. -/
example {E Γ Δ α β} (plan : FailureExecution.RuntimePlan) (known : Bool) (ty : STy)
    (locals : Locals E.layout Δ) (first : Solidity.Source.EM E Δ α)
    (next : α → Solidity.Source.EM E Δ β) (state : State E Γ) :
    AM.forget ((AM.preflight plan (AM.withLibraryCalldata known ty
      (AM.attempt (AM.sub locals (AM.lift first >>= fun v => AM.lift (next v)))))).run state) =
    some ((FailureExecution.preflight plan (Solidity.Source.withLibraryCalldata known ty
      (Solidity.Source.EM.attempt (Solidity.Source.EM.sub locals (first >>= next))))).run state) := by
  rw [← AM.lift_bind, ← AM.lift_sub, ← AM.lift_attempt,
    ← AM.lift_withLibraryCalldata, ← AM.lift_preflight, AM.lift_run, AM.forget_inject]

/-- Open recursive requests for argument evaluation. A handler receives the
structural child path; it is responsible for evaluating the requested syntax,
including entering decorated callees. No request evaluates opaque legacy code. -/
inductive ArgumentRequest (E : Env) (Γ : RCtx) : Type → Type where
  | expr {τ} (expression : RExpr E Γ τ) : ArgumentRequest E Γ (RVal E.layout τ)
  | args {τs} (arguments : RArgs E Γ τs) : ArgumentRequest E Γ (RVals E.layout τs)
  | converted {τs} (arguments : RConvArgs E Γ τs) : ArgumentRequest E Γ (Vals E.layout τs)
  | reversed {τs} (arguments : RArgs E Γ τs) : ArgumentRequest E Γ (RVals E.layout τs)

abbrev ArgumentHandler (E : Env) (Γ : RCtx) :=
  {α : Type} → List Nat → ArgumentRequest E Γ α → AM E Γ α

namespace ArgumentStep
variable {E : Env} {Γ : RCtx}

/-- Successor-horizon body of Source.evalPair. Paths identify syntax positions,
while the pipeline determines which operand is visited first. -/
def pair (pipeline : Roadmap.Pipeline) (handle : ArgumentHandler E Γ) (path : List Nat)
    {σ τ} (a : RExpr E Γ σ) (b : RExpr E Γ τ) : AM E Γ (RVal E.layout σ × RVal E.layout τ) :=
  match pipeline with
  | .legacy => do
    let y ← handle (path ++ [1]) (.expr b)
    let x ← handle (path ++ [0]) (.expr a)
    pure (x, y)
  | .viaIR => do
    let x ← handle (path ++ [0]) (.expr a)
    let y ← handle (path ++ [1]) (.expr b)
    pure (x, y)

/-- Successor-horizon body: recursive requests use the predecessor horizon. -/
def args (handle : ArgumentHandler E Γ) (path : List Nat) {τs}
    (es : RArgs E Γ τs) : AM E Γ (RVals E.layout τs) :=
  match es with
  | .nil => pure .nil
  | .cons e rest => do
    let v ← handle (path ++ [0]) (.expr e)
    pure (.cons v (← handle (path ++ [1]) (.args rest)))

def converted (F : Fr) (n : Nat) (handle : ArgumentHandler E Γ) (path : List Nat) {τs}
    (es : RConvArgs E Γ τs) : AM E Γ (Vals E.layout τs) :=
  match es with
  | .nil => pure .nil
  | .cons (τ := τ) e _ rest => do
    let value ← handle (path ++ [0]) (.expr e)
    let v ← AM.lift (do getV (← convRV F n τ value))
    pure (.cons v (← handle (path ++ [1]) (.converted rest)))

def reversed (handle : ArgumentHandler E Γ) (path : List Nat) {τs}
    (es : RArgs E Γ τs) : AM E Γ (RVals E.layout τs) :=
  match es with
  | .nil => pure .nil
  | .cons e rest => do
    let vs ← handle (path ++ [1]) (.reversed rest)
    pure (.cons (← handle (path ++ [0]) (.expr e)) vs)

/-- Lvalue successor step. Base and index expressions remain recursive requests;
only unchanged storage/memory operations are lifted. Their original order,
conversion failures and index panics are preserved. -/
def location (F : Fr) (n : Nat) (handle : ArgumentHandler E Γ) (path : List Nat)
    {τ} (l : RLVal E Γ τ) : AM E Γ (Loc E.layout Γ τ) :=
  match l with
  | .local i => pure (.local i)
  | .state d _ _ => pure (.stor d.path)
  | .indexArray a _ i _ => do
    let av ← AM.lift (getV (← handle (path ++ [0]) (.expr a)))
    let k ← AM.lift (indexNat (← handle (path ++ [1]) (.expr i)))
    AM.lift (indexLoc F av k)
  | .indexMapping a k => do
    match ← AM.lift (getV (← handle (path ++ [0]) (.expr a))) with
    | .storRef _ p =>
      let key ← handle (path ++ [1]) (.expr k)
      pure (.stor (p.go (← AM.lift (keyStep F n key))))
    | _ => AM.halt (.stuck "mapping not in storage")
  | .indexBytes a _ i _ => do
    let av ← AM.lift (getV (← handle (path ++ [0]) (.expr a)))
    let k ← AM.lift (indexNat (← handle (path ++ [1]) (.expr i)))
    match av with
    | .memRef _ addr => pure (.memByte addr k)
    | .storRef _ p =>
      if k < (← AM.lift (readLen F p)) then pure (.stor (p.go (.index k)))
      else AM.lift (Solidity.Source.EM.lift (panic .index))
    | _ => AM.halt (.stuck "byte index")
  | .member a _ i _ => do
    match ← AM.lift (getV (← handle (path ++ [0]) (.expr a))) with
    | .storRef _ p => pure (.stor (p.go (.field i)))
    | .memRef _ addr => pure (.mem addr i)
    | _ => AM.halt (.stuck "member")

/-- Comparison handler only, for the exact embedding proofs below. This is not
an implementation of recursive annotated evaluation. All legacy plans and
calldata-knowledge inputs are retained without a premise. -/
def legacyHandler (G : Glob E) (F : Fr) (n : Nat)
    (plan : FailureExecution.RuntimePlan) (known : Bool) : ArgumentHandler E Γ :=
  fun _ request => match request with
  | .expr e => AM.lift (evalE G F n e plan known)
  | .args es => AM.lift (evalArgs G F n es plan known)
  | .converted es => AM.lift (evalConvArgs G F n es plan known)
  | .reversed es => AM.lift (evalArgsRev G F n es plan known)

private theorem lift_pure {α} (v : α) : AM.lift (pure v : Solidity.Source.EM E Γ α) = pure v := rfl

/-- Exact action equality includes every failure and complete post-state. -/
theorem pair_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {σ τ} (a : RExpr E Γ σ) (b : RExpr E Γ τ) :
    pair G.pipeline (legacyHandler G F n plan known) path a b =
      AM.lift (evalPair G F (n + 1) a b plan known) := by
  cases h : G.pipeline <;> simp only [pair, evalPair, h, legacyHandler, AM.lift_bind, lift_pure]

theorem args_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {τs} (es : RArgs E Γ τs) :
    args (legacyHandler G F n plan known) path es =
      AM.lift (evalArgs G F (n + 1) es plan known) := by
  cases es <;> simp only [args, evalArgs, legacyHandler, AM.lift_bind, lift_pure]

theorem converted_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {τs} (es : RConvArgs E Γ τs) :
    converted F n (legacyHandler G F n plan known) path es =
      AM.lift (evalConvArgs G F (n + 1) es plan known) := by
  cases es <;> simp only [converted, evalConvArgs, legacyHandler, AM.lift_bind, lift_pure,
    bind_assoc]

theorem reversed_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {τs} (es : RArgs E Γ τs) :
    reversed (legacyHandler G F n plan known) path es =
      AM.lift (evalArgsRev G F (n + 1) es plan known) := by
  cases es <;> simp only [reversed, evalArgsRev, legacyHandler, AM.lift_bind, lift_pure]

private theorem bind_congr {α β} (action : AM E Γ α) (left right : α → AM E Γ β)
    (same : ∀ value, left value = right value) : (action >>= left) = (action >>= right) :=
  congrArg (fun next => action >>= next) (funext same)

theorem location_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {τ} (l : RLVal E Γ τ) :
    location F n (legacyHandler G F n plan known) path l =
      AM.lift (evalLoc G F (n + 1) l plan known) := by
  cases l <;> simp only [location, evalLoc, legacyHandler, AM.lift_bind, lift_pure]
  case indexMapping =>
    apply bind_congr; intro value
    apply bind_congr; intro av
    cases av <;> simp only [AM.lift_bind, lift_pure] <;> rfl
  case indexBytes =>
    apply bind_congr; intro value
    apply bind_congr; intro av
    apply bind_congr; intro index
    apply bind_congr; intro k
    cases av <;> simp only [AM.lift_bind, lift_pure]
    all_goals first
      | rfl
      | (apply bind_congr; intro len; split <;> rfl)
  case member =>
    apply bind_congr; intro value
    apply bind_congr; intro av
    cases av <;> rfl

/-- Concrete order control: both operands mutate the same Source local. The
final locals distinguish legacy right-first from viaIR left-first; the returned
pair remains in syntactic operand order. -/
example {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let h : ArgumentHandler E [.bool] := legacyHandler G F 3 none true
    let a : RExpr E [.bool] .bool := .assign (.local .here) (.bool true)
    let b : RExpr E [.bool] .bool := .assign (.local .here) (.bool false)
    (pair .legacy h [] a b).run (.cons (.bool false) .nil, state) =
      (.ok (.val (.bool true), .val (.bool false)), (.cons (.bool true) .nil, state)) ∧
    (pair .viaIR h [] a b).run (.cons (.bool false) .nil, state) =
      (.ok (.val (.bool true), .val (.bool false)), (.cons (.bool false) .nil, state)) := by
  exact ⟨rfl, rfl⟩

/-- Open-handler refusal control, not a whole-program reachability claim. The
handler checks an actual state-mutating Source guard at the requested path.
Only the first requested operand handler runs, with exact before/after refusal
snapshots; this control does not evaluate the requested operand expression. -/
example {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"operand-visit", .assign (.local .here) (.bool false)⟩
    let point := fun path => (⟨.items (R := []) (M := false) (k := .body) guard .nil,
      path, [], G, F, 0, none, none, true⟩ : Point E [.bool])
    let before : State E [.bool] := (.cons (.bool true) .nil, state)
    let after : State E [.bool] := (.cons (.bool false) .nil, state)
    let h : ArgumentHandler E [.bool] := fun path _ => do
      AM.check (fun e => AM.lift (do let .bool v ← getV (← evalE G F 3 e); pure v)) (point path)
      AM.halt .timeout
    (pair .legacy h [7] (.bool true) (.bool true)).run before =
      (.error (.refused ⟨[.bool], point [7, 1], before, after⟩), after) ∧
    (pair .viaIR h [7] (.bool true) (.bool true)).run before =
      (.error (.refused ⟨[.bool], point [7, 0], before, after⟩), after) := by
  exact ⟨rfl, rfl⟩

/-- Ordinary failure and insufficient-fuel handlers cannot become refusals;
empty argument lists complete without consulting the handler. -/
example {E Γ} (state : State E Γ) (why : Solidity.Source.Halt) (e : RExpr E Γ .bool) :
    let h : ArgumentHandler E Γ := fun _ _ => AM.halt why
    (args h [] .nil).run state = (.ok .nil, state) ∧
    (args h [] (.cons e .nil)).run state = (.error (.source why), state) := by
  exact ⟨rfl, rfl⟩

end ArgumentStep

end Solidity.Source.AssumptionV2
