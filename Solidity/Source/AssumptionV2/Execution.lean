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

/-- Recursive operations needed by one expression layer. Every callback is at
its predecessor horizon and receives a Source traversal path. Global/frame/plan/
calldata context is captured by the interpreter constructing this record. The
record alone does not determine the meaning of annotated execution. -/
structure ExpressionCalls (E : Env) where
  arguments : {Γ : RCtx} → ArgumentHandler E Γ
  pair : {Γ : RCtx} → List Nat → {σ τ : STy} → RExpr E Γ σ → RExpr E Γ τ →
    AM E Γ (RVal E.layout σ × RVal E.layout τ)
  location : {Γ : RCtx} → List Nat → {τ : STy} → RLVal E Γ τ → AM E Γ (Loc E.layout Γ τ)
  builtin : {Γ : RCtx} → List Nat → {σs : List STy} → Builtin → RArgs E Γ σs →
    (τ : STy) → AM E Γ (RVal E.layout τ)
  internal : List Nat → Decl → {ps : List STy} → Vals E.layout ps →
    (rs : List STy) → AM E [] (RVal E.layout (STy.ret rs))
  address : List Nat → Roadmap.Address → Roadmap.Word → Roadmap.Bytes → Bool → AM E [] Roadmap.Outcome
  pay : {Γ : RCtx} → List Nat → RExpr E Γ (.address true) → RExpr E Γ (.int IntTy.u256) →
    AM E Γ Roadmap.Outcome

namespace ExpressionStep
variable {E : Env} {Γ : RCtx}
open Solidity.Source.EM

/-- Complete successor layer of Source.evalE, without closing recursion. Syntax
positions are numbered left-to-right even when evaluation runs right-to-left.
Constant initializers and call entries are lookup/entry edges; their final
reachability must follow actual lookup/dispatch. Declaration stacks belong to entry. -/
def run (G : Glob E) (F : Fr) (n : Nat) (calldataKnown : Bool)
    (calls : ExpressionCalls E) (path : List Nat) {τ : STy} (e : RExpr E Γ τ) :
    AM E Γ (RVal E.layout τ) :=
  let action : AM E Γ (RVal E.layout τ) :=
    match e with
    | .const q => pure (.const q)
    | .bytesLit nl len => pure (.hex nl.value len)
    | .addressLit ds =>
      let v := ds.foldl (fun acc d => acc * 16 + d.val) 0
      pure (.val (.address ⟨v % 2 ^ 160, Nat.mod_lt _ (by decide)⟩))
    | .bool b => pure (.val (.bool b))
    | .str bs => pure (.strLit bs)
    | .local i => do return .val ((← (AM.lift (locals))).get i)
    | .state (τ := τ) d _ =>
      if d.isConst then do
        match G.prog.consts d with
        | some ri =>
          let (v, _) ← AM.sub (L0 E) (calls.arguments (path ++ [0]) (.expr ri.e))
          if h : ri.τ = τ then return h ▸ v else AM.halt (.stuck "constant type")
        | none => AM.halt (.stuck "constant without a value")
      else if τ.byRef then do return .val (← (AM.lift (storRef τ d.path)))
      else do return .val (← (AM.lift (readAt F d.path τ)))
    | .this _ => pure (.val (.contract F.this))
    | .tuple es => do return .tuple (← calls.arguments (path ++ [0]) (.args es))
    | .conv (τ := τ) a _ => do (AM.lift (convRV F n τ (← calls.arguments (path ++ [0]) (.expr a))))
    | .convExplicit (τ := τ) a _ => do (AM.lift (convExplicitRV F n τ (← calls.arguments (path ++ [0]) (.expr a))))
    | .unary op a => do
      let x ← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr a))))
      return .val (← (AM.lift (lift (unaryVal F.checked op x))))
    | .incDec inc pre l => do
      let loc ← calls.location (path ++ [0]) l
      let old ← (AM.lift (readLoc F loc))
      let new ← (AM.lift (lift (incDecVal F.checked inc old)))
      (AM.lift (writeLoc F n loc new))
      return .val (if pre then new else old)
    | .delete l => do
      (AM.lift (deleteLoc F n (← calls.location (path ++ [0]) l)))
      return RVal.unit
    | .binary op a b => do
      if op = .and || op = .or then
        let x ← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr a))))
        match x.key with
        | some kx =>
          if (op = .and && kx = 0) || (op = .or && kx = 1) then return .val x
          else return .val (← (AM.lift (getV (← calls.arguments (path ++ [1]) (.expr b)))))
        | none => AM.halt (.stuck "logical operand")
      else
        let (x, y) ← calls.pair path a b
        return .val (← (AM.lift (lift (binVal F.checked op (← (AM.lift (getV x))) (← (AM.lift (getV y)))))))
    | .compare op a b => do
      let (x, y) ← calls.pair path a b
      return .val (.bool (← (AM.lift (lift (cmpVal op (← (AM.lift (getV x))) (← (AM.lift (getV y))))))))
    | .compareConst op qa qb => do return .val (.bool (← (AM.lift (lift (cmpConst op qa qb)))))
    | .shiftLike op a b _ => do
      let (x, k) ← calls.pair path a b
      return .val (← (AM.lift (lift (shiftVal F.checked op (← (AM.lift (lift k.amount))) (← (AM.lift (getV x)))))))
    | .cond c a b => do
      match ← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr c)))) with
      | .bool true => calls.arguments (path ++ [1]) (.expr a)
      | _ => calls.arguments (path ++ [2]) (.expr b)
    | .assign l rhs => do
      let v ← calls.arguments (path ++ [1]) (.expr rhs)
      let loc ← calls.location (path ++ [0]) l
      let x ← (AM.lift (getV v))
      (AM.lift (writeLoc F n loc x))
      return .val x
    | .compound (τ := τ) op l rhs _ => do
      let v ← calls.arguments (path ++ [1]) (.expr rhs)
      let loc ← calls.location (path ++ [0]) l
      let old ← (AM.lift (readLoc F loc))
      let new ← match op.kind? with
        | some .shift =>
          (AM.lift (lift (shiftVal F.checked (if op = .shl then .shl else if op = .sar then .sar else .shr) (← (AM.lift (lift v.amount))) old)))
        | _ => do
          let y ← (AM.lift (getV (← (AM.lift (convRV F n τ v)))))
          (AM.lift (lift (binVal F.checked (AssignOp.binOp op) old y)))
      (AM.lift (writeLoc F n loc new))
      return .val new
    | .indexArray (τ := τ) a i _ => do
      let av ← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr a))))
      let k ← (AM.lift (indexNat (← calls.arguments (path ++ [1]) (.expr i))))
      let loc ← (AM.lift (indexLoc F av k))
      return .val (← (AM.lift (readLoc F loc)))
    | .indexMapping (τv := τv) a k => do
      match ← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr a)))) with
      | .storRef _ p =>
        let s ← (AM.lift (keyStep F n (← calls.arguments (path ++ [1]) (.expr k))))
        return .val (← (AM.lift (readLoc F (Loc.stor (τ := τv) (p.go s)))))
      | _ => AM.halt (.stuck "mapping not in storage")
    | .indexBytes a i _ => do
      let av ← calls.arguments (path ++ [0]) (.expr a)
      let k ← (AM.lift (indexNat (← calls.arguments (path ++ [1]) (.expr i))))
      match av with
      | .val (.fixedBytes bs _) =>
        match bs[k]? with
        | some b => return .val (Val.fixedBytes (n := 1) (h := by decide) [b] rfl)
        | none => (AM.lift (lift (panic .index)))
      | .val (.memRef _ addr) => return .val (← (AM.lift (readLoc F (Loc.memByte addr k))))
      | .val (.storRef _ p) =>
        if k < (← (AM.lift (readLen F p))) then return .val (← (AM.lift (readAt F (p.go (.index k)) (.fixedBytes 1 (by decide)))))
        else (AM.lift (lift (panic .index)))
      | .val (.cdRef _ off len) => return .val (← (AM.lift (lift (cdByte F off len k))))
      | _ => AM.halt (.stuck "byte index")
    | .length (ρ := ρ) a _ => do
      let k ← (AM.lift (lengthOf F (← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr a)))))))
      match ρ with
      | .int t => return .val (intWrap t k)
      | _ => AM.halt (.stuck "length type")
    | .payable a => do
      match ← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr a)))) with
      | .address x | .contract x => return .val (.address x)
      | _ => AM.halt (.stuck "payable")
    | .call (rs := rs) d _ args => do
      let vs ← calls.arguments (path ++ [0]) (.converted args)
      let (r, _) ← AM.sub (L0 E) (calls.internal (path ++ [1]) d vs rs)
      return r
    | .magic (τ := τ) b m _ =>
      match b, m, τ with
      | .msg, "sender", .address _ => pure (.val (.address F.sender))
      | .msg, "value", .int t => do return .val (← (AM.lift (lift (mkInt t F.value.val))))
      | .block, "timestamp", .int t => do return .val (← (AM.lift (lift (mkInt t G.timestamp.val))))
      | _, _, _ => AM.halt (.stuck "magic member")
    | .balance a => do
      match ← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr a)))) with
      | .address x =>
        let s ← (AM.lift (st))
        let w := match (s.ex.world.accounts x).code with
          | some _ => Monetary.wordView (s.ex.world.accounts x).balance
          | none => G.fixed.ledger G.balance0 s.events x
        return .val (intWrap IntTy.u256 w.val)
    | .builtin (τ := τ) b args _ => calls.builtin (path ++ [0]) b args τ
    | .member (τ := τ) a i _ => do
      match ← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr a)))) with
      | .storRef _ p => return .val (← (AM.lift (readLoc F (Loc.stor (τ := τ) (p.go (.field i))))))
      | .memRef _ addr => return .val (← (AM.lift (readLoc F (Loc.mem (τ := τ) addr i))))
      | _ => AM.halt (.stuck "member of calldata")
    | .structNew (dn := dn) _ args => do
      let vs ← calls.arguments (path ++ [0]) (.converted args)
      let fs ← (AM.lift (fieldsOf vs (E.layout.fields dn)))
      return .val (← (AM.lift (allocRef (Data.struct (l := .memory) (d := dn) fs))))
    | .extCall (rs := rs) target d _ value args => do
      let a ← match ← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr target)))) with
        | .contract x => pure x
      let v ← match ← (AM.lift (getV (← calls.arguments (path ++ [1]) (.expr value)))) with
        | .int x _ => pure x
      let vs ← calls.arguments (path ++ [2]) (.converted args)
      let ps := match d.fnSig E with | some (ps, _) => ps | none => []
      let input := G.selector (sigOf E.layout d.name ps) ++ (← (AM.lift (encodeVals F n false vs.toR)))
      if (← (AM.lift (instanceAt G a))).isNone && !G.hasCode (← (AM.lift (st))).events a then AM.halt (.revert [])
      let (out, _) ← AM.sub (L0 E) (calls.address (path ++ [3]) a ⟨v.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩ input
        (d.fnMut == some .view || d.fnMut == some .pure))
      (AM.lift (extReturn rs out))
    | .transfer a v => do
      match ← calls.pay path a v with
      | .success _ => return RVal.unit
      | .revert d => AM.halt (.revert d)
    | .send a v => do
      match ← calls.pay path a v with
      | .success _ => return .val (.bool true)
      | .revert _ => return .val (.bool false)
    | .abiEncode k args => do
      let vs ← calls.arguments (path ++ [0]) (.args args)
      let data ← match k, vs with
        | .encode, vs => (AM.lift (encodeVals F n false vs))
        | .encodePacked, vs => (AM.lift (encodeVals F n true vs))
        | .encodeWithSelector, .cons s vs => do
          let sel := (← (AM.lift (getV (← (AM.lift (convRV F n (.fixedBytes 4 (by decide)) s)))))).bytesOf
          pure (sel ++ (← (AM.lift (encodeVals F n false vs))))
        | .encodeWithSignature, .cons s vs => do
          let sig ← (AM.lift (bytesOfRV F n s))
          pure ((wordBytes (G.fixed.hash sig)).take 4 ++ (← (AM.lift (encodeVals F n false vs))))
        | _, _ => AM.halt (.stuck "abi arguments")
      return .val (← (AM.lift (allocRef (Data.bytes (l := .memory) data))))
    | .assignCopy (τ := τ) l rhs _ => do
      let v ← calls.arguments (path ++ [1]) (.expr rhs)
      match ← calls.location (path ++ [0]) l with
      | .stor p =>
        (AM.lift (copyInto F n τ p v))
        return .val (← (AM.lift (storRef τ p)))
      | _ => AM.halt (.stuck "copy target")
    | .abiDecode (τs := τs) data _ _ => do
      let v ← calls.arguments (path ++ [0]) (.expr data)
      (AM.lift (abiDecodeData (← (AM.lift (bytesOfRV F n v))) τs))
    | .inlineArray args _ => do
      let vs ← calls.arguments (path ++ [0]) (.converted args)
      return .val (← (AM.lift (allocRef (inlineData vs))))
    | .newArray (τ := τ) _ len _ => do
      let k ← (AM.lift (indexNat (← calls.arguments (path ++ [0]) (.expr len))))
      if 2 ^ 64 ≤ k then (AM.lift (lift (panic .alloc)))
      else return .val (← (AM.lift (allocRef (← (AM.lift (lift (newData τ k)))))))
    | .slice a _ s _ e _ toEnd => do
      let av ← (AM.lift (getV (← calls.arguments (path ++ [0]) (.expr a))))
      let si ← (AM.lift (indexNat (← calls.arguments (path ++ [1]) (.expr s))))
      let ei ← (AM.lift (indexNat (← calls.arguments (path ++ [2]) (.expr e))))
      return .val (← (AM.lift (lift (sliceR av si ei toEnd))))
  AM.withLibraryCalldata calldataKnown τ action

/-- Legacy comparison only; never used as an annotated interpreter fallback. -/
def legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) : ExpressionCalls E where
  arguments := ArgumentStep.legacyHandler G F n plan known
  pair {Γ} _ {σ τ} a b := AM.lift (evalPair G F n a b plan known)
  location {Γ} _ {τ} l := AM.lift (evalLoc G F n l plan known)
  builtin {Γ} _ {σs} b args τ := AM.lift (evalBuiltin G F n b args τ plan known)
  internal _ d {ps} vs rs := AM.lift (callInternal G F n d vs rs plan known)
  address _ a v input static := AM.lift (callAddr G F n a v input static plan)
  pay {Γ} _ a v := AM.lift (Solidity.Source.pay G F n a v plan known)

private theorem lift_pure {α} (v : α) : AM.lift (pure v : Solidity.Source.EM E Γ α) = pure v := rfl

private theorem lift_halt {α} (why : Solidity.Source.Halt) :
    AM.lift (Solidity.Source.EM.halt why : Solidity.Source.EM E Γ α) = AM.halt why := rfl

private theorem legacy_part0 (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {τ} (e : RExpr E Γ τ)
    (h : 0 ≤ e.ctorIdx ∧ e.ctorIdx < 12) : run G F n known (legacy G F n plan known) path e =
      AM.lift (evalE G F (n + 1) e plan known) := by
  cases e <;> first
    | (exfalso; simp only [RExpr.ctorIdx] at h; omega)
    | (simp only [run, evalE, legacy, ArgumentStep.legacyHandler,
        AM.lift_withLibraryCalldata, AM.lift_bind, AM.lift_sub, lift_pure])
  all_goals apply congrArg (AM.withLibraryCalldata known _)
  all_goals repeat' first
    | (with_reducible rfl)
    | (with_reducible apply ArgumentStep.bind_congr)
    | intro value
    | (split <;> simp_all only [AM.lift_bind, AM.lift_sub, lift_pure, lift_halt, bind_assoc, pure_bind])
    | (simp only [AM.lift_bind, AM.lift_sub, lift_pure, lift_halt, bind_assoc, pure_bind]
       first | rfl | with_reducible apply ArgumentStep.bind_congr)
  case state =>
    rename_i d hd
    by_cases hc : d.isConst = true
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases hi : G.prog.consts d with
      | none => simp only [hi, lift_halt]
      | some ri =>
        simp only [hi, AM.lift_bind, AM.lift_sub]
        apply ArgumentStep.bind_congr
        intro value
        by_cases ht : ri.τ = τ <;> simp only [ht, ↓reduceDIte, lift_pure, lift_halt]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      split <;> simp_all only [AM.lift_bind, lift_pure]

private theorem legacy_part1 (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {τ} (e : RExpr E Γ τ)
    (h : 12 ≤ e.ctorIdx ∧ e.ctorIdx < 24) : run G F n known (legacy G F n plan known) path e =
      AM.lift (evalE G F (n + 1) e plan known) := by
  cases e <;> first
    | (exfalso; simp only [RExpr.ctorIdx] at h; omega)
    | (simp only [run, evalE, legacy, ArgumentStep.legacyHandler,
        AM.lift_withLibraryCalldata, AM.lift_bind, AM.lift_sub, lift_pure])
  all_goals apply congrArg (AM.withLibraryCalldata known _)
  all_goals repeat' first
    | (with_reducible rfl)
    | (with_reducible apply ArgumentStep.bind_congr)
    | intro value
    | (split <;> simp_all only [AM.lift_bind, AM.lift_sub, lift_pure, lift_halt, bind_assoc, pure_bind])
    | (simp only [AM.lift_bind, AM.lift_sub, lift_pure, lift_halt, bind_assoc, pure_bind]
       first | rfl | with_reducible apply ArgumentStep.bind_congr)

private theorem legacy_part2 (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {τ} (e : RExpr E Γ τ)
    (h : 24 ≤ e.ctorIdx ∧ e.ctorIdx < 36) : run G F n known (legacy G F n plan known) path e =
      AM.lift (evalE G F (n + 1) e plan known) := by
  cases e <;> first
    | (exfalso; simp only [RExpr.ctorIdx] at h; omega)
    | (simp only [run, evalE, legacy, ArgumentStep.legacyHandler,
        AM.lift_withLibraryCalldata, AM.lift_bind, AM.lift_sub, lift_pure])
  all_goals apply congrArg (AM.withLibraryCalldata known _)
  all_goals repeat' first
    | (with_reducible rfl)
    | (with_reducible apply ArgumentStep.bind_congr)
    | intro value
    | (split <;> simp_all only [AM.lift_bind, AM.lift_sub, lift_pure, lift_halt, bind_assoc, pure_bind])
    | (simp only [AM.lift_bind, AM.lift_sub, lift_pure, lift_halt, bind_assoc, pure_bind]
       first | rfl | with_reducible apply ArgumentStep.bind_congr)

private theorem legacy_part3 (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {τ} (e : RExpr E Γ τ)
    (h : 36 ≤ e.ctorIdx ∧ e.ctorIdx < 60) : run G F n known (legacy G F n plan known) path e =
      AM.lift (evalE G F (n + 1) e plan known) := by
  cases e <;> first
    | (exfalso; simp only [RExpr.ctorIdx] at h; omega)
    | (simp only [run, evalE, legacy, ArgumentStep.legacyHandler,
        AM.lift_withLibraryCalldata, AM.lift_bind, AM.lift_sub, lift_pure])
  all_goals apply congrArg (AM.withLibraryCalldata known _)
  all_goals repeat' first
    | (with_reducible rfl)
    | (with_reducible apply ArgumentStep.bind_congr)
    | intro value
    | (split <;> simp_all only [AM.lift_bind, AM.lift_sub, lift_pure, lift_halt, bind_assoc, pure_bind])
    | (simp only [AM.lift_bind, AM.lift_sub, lift_pure, lift_halt, bind_assoc, pure_bind]
       first | rfl | with_reducible apply ArgumentStep.bind_congr)

/-- Exact successor equality for every typed expression, runtime plan, calldata
flag and structural path, including complete failure post-state. -/
theorem run_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {τ} (e : RExpr E Γ τ) :
    run G F n known (legacy G F n plan known) path e =
      AM.lift (evalE G F (n + 1) e plan known) := by
  by_cases h0 : e.ctorIdx < 12
  · exact legacy_part0 G F n plan known path e (by omega)
  by_cases h1 : e.ctorIdx < 24
  · exact legacy_part1 G F n plan known path e (by omega)
  by_cases h2 : e.ctorIdx < 36
  · exact legacy_part2 G F n plan known path e (by omega)
  have h3 : e.ctorIdx < 60 := by cases e <;> simp only [RExpr.ctorIdx] <;> omega
  exact legacy_part3 G F n plan known path e (by omega)

end ExpressionStep

namespace BuiltinStep
variable {E : Env} {Γ : RCtx}
open Solidity.Source.EM Solidity.Roadmap

/-- The nonrecursive part of a builtin, after its arguments have actually run.
Conversions, hashing/precompiles and ordinary failures use unchanged Source rules. -/
def finish (G : Glob E) (F : Fr) (n : Nat) (b : Builtin) {σs : List STy}
    (args : RArgs E Γ σs) (vs : RVals E.layout σs) (τ : STy) : Solidity.Source.EM E Γ (RVal E.layout τ) := do
  let res : EM E Γ (RVal E.layout τ) := do
    if h : τ = .tuple [] then return h ▸ RVal.unit else halt (.stuck "builtin result")
  let none' : EM E Γ (RVal E.layout τ) := halt (.stuck "builtin")
  let hashArg : EM E Γ Bytes := match vs with
    | .cons x _ => do bytesOfRV F n (← convRV F n (.bytes .memory) x)
    | .nil => halt (.stuck "builtin")
  match b with
  | .require =>
    match vs with
    | .cons c rest => do
      match ← getV c with
      | .bool true => res
      | _ =>
        match rest with
        | .cons m _ => halt (.revert (errorData (← bytesOfRV F n m)))
        | _ => halt (.revert [])
    | .nil => none'
  | .assert =>
    match vs with
    | .cons c _ => do
      match ← getV c with
      | .bool true => res
      | _ => lift (panic .assert)
    | .nil => none'
  | .revert =>
    match vs with
    | .nil => halt (.revert [])
    | .cons m _ => halt (.revert (errorData (← bytesOfRV F n m)))
  | .keccak256 => do ret32 τ (wordBytes (G.fixed.hash (← hashArg)))
  | .sha256 => do ret32 τ ((G.fixed.evm.precompile .sha256 (← hashArg)).getD [])
  | .ripemd160 => do ret32 τ (((G.fixed.evm.precompile .ripemd160 (← hashArg)).getD []).drop 12)
  | .addmod | .mulmod =>
    match vs with
    | .nil => none'
    | .cons x r1 =>
    match r1 with
    | .nil => none'
    | .cons y r2 =>
    match r2 with
    | .nil => none'
    | .cons k _ => do
      let u := fun {σ : STy} (v : RVal E.layout σ) => do
        match ← getV (← convRV F n (.int IntTy.u256) v) with
        | .int i _ => pure i
      let (a, c, m) ← match G.pipeline with
        | .legacy => do let m ← u k; let c ← u y; let a ← u x; pure (a, c, m)
        | .viaIR => do let a ← u x; let c ← u y; let m ← u k; pure (a, c, m)
      if m = 0 then lift (panic .divZero)
      else
        let r := if b = .addmod then (a + c) % m else (a * c) % m
        match τ with
        | .int t => return .val (intWrap t r)
        | _ => halt (.stuck "addmod type")
  | .ecrecover =>
    match vs with
    | .nil => none'
    | .cons h r1 =>
    match r1 with
    | .nil => none'
    | .cons v r2 =>
    match r2 with
    | .nil => none'
    | .cons r r3 =>
    match r3 with
    | .nil => none'
    | .cons s _ => do
      let w := fun {σ : STy} (x : RVal E.layout σ) (ρ : STy) => do
        match (← getV (← convRV F n ρ x)).word with
        | some w => pure (wordBytes w)
        | none => halt (.stuck "ecrecover argument")
      let input := (← w h STy.bytes32) ++ (← w v (.int IntTy.u8)) ++ (← w r STy.bytes32) ++ (← w s STy.bytes32)
      let out := (G.fixed.evm.precompile .ecrecover input).getD []
      match τ with
      | .address _ => return .val (.address ⟨beValue out % 2 ^ 160, Nat.mod_lt _ (by decide)⟩)
      | _ => halt (.stuck "ecrecover type")
  | _ => none'

/-- Complete builtin successor. Argument callbacks are predecessor computations;
legacy addmod/mulmod argument order is reversed, independently of syntax paths.
The argument edge follows the expression-to-builtin edge in ExpressionStep. -/
def run (G : Glob E) (F : Fr) (n : Nat) (handle : ArgumentHandler E Γ)
    (path : List Nat) {σs} (b : Builtin) (args : RArgs E Γ σs) (τ : STy) : AM E Γ (RVal E.layout τ) := do
  let vs ← if (b = .addmod || b = .mulmod) && G.pipeline = .legacy then
      handle (path ++ [0]) (.reversed args)
    else handle (path ++ [0]) (.args args)
  AM.lift (finish G F n b args vs τ)

theorem run_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {σs} (b : Builtin) (args : RArgs E Γ σs) (τ : STy) :
    run G F n (ArgumentStep.legacyHandler G F n plan known) path b args τ =
      AM.lift (evalBuiltin G F (n + 1) b args τ plan known) := by
  simp only [run, evalBuiltin, AM.lift_bind]
  split <;> simp only [AM.lift_bind, ArgumentStep.legacyHandler]
  all_goals apply ArgumentStep.bind_congr
  all_goals intro vs
  all_goals rfl

/-- Actual argument mutation precedes builtin completion or ordinary panic.
These controls use the real predecessor evaluator, not a synthetic callback. -/
example {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let h : ArgumentHandler E [.bool] := ArgumentStep.legacyHandler G F 6 none true
    let yes : RArgs E [.bool] [.bool] := .cons (.assign (.local .here) (.bool true)) .nil
    let no : RArgs E [.bool] [.bool] := .cons (.assign (.local .here) (.bool false)) .nil
    (run G F 6 h [] .assert yes (.tuple [])).run (.cons (.bool false) .nil, state) =
      (.ok .unit, (.cons (.bool true) .nil, state)) ∧
    (run G F 6 h [] .assert no (.tuple [])).run (.cons (.bool true) .nil, state) =
      (.error (.source (.revert (panicData .assert))), (.cons (.bool false) .nil, state)) := by
  exact ⟨rfl, rfl⟩

/-- Insufficient argument fuel and ordinary revert retain their exact state;
no ordinary failure is reclassified as assumption refusal. -/
example {E : Env} (G : Glob E) (F : Fr) (state : State E Γ) :
    (run G F 0 (ArgumentStep.legacyHandler G F 0 none true) [] .assert
      (.cons (.bool true) .nil) (.tuple [])).run state = (.error (.source .timeout), state) ∧
    (run G F 1 (ArgumentStep.legacyHandler G F 1 none true) [] .revert .nil
      (.tuple [])).run state = (.error (.source (.revert [])), state) := by
  exact ⟨rfl, rfl⟩

end BuiltinStep

namespace PaymentStep
variable {E : Env} {Γ : RCtx}

/-- Complete payment successor, including address-before-value evaluation and
entry through an empty local scope. The final path edge is a call-entry edge. -/
def run (calls : ExpressionCalls E) (path : List Nat)
    (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) : AM E Γ Roadmap.Outcome := do
  let x ← match ← AM.lift (getV (← calls.arguments (path ++ [0]) (.expr a))) with
    | .address x => pure x
  let w ← match ← AM.lift (getV (← calls.arguments (path ++ [1]) (.expr v))) with
    | .int i _ => pure i
  let (out, _) ← AM.sub (L0 E) (calls.address (path ++ [2]) x
    ⟨w.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩ [] false)
  pure out

theorem run_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) :
    run (ExpressionStep.legacy G F n plan known) path a v =
      AM.lift (Solidity.Source.pay G F (n + 1) a v plan known) := by
  simp only [run, Solidity.Source.pay, ExpressionStep.legacy, ArgumentStep.legacyHandler,
    AM.lift_bind, AM.lift_sub, ExpressionStep.lift_pure]
  repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, AM.lift_sub, ExpressionStep.lift_pure,
        bind_assoc, pure_bind, Val.address.injEq]
    | split

end PaymentStep

/-- The two recursive exits of an address call. Actual instance lookup, transfer,
preflight and event rules remain in the successor, not in caller-supplied evidence. -/
structure AddressCalls (E : Env) where
  enter : List Nat → Roadmap.Address → Roadmap.Address → Roadmap.Word → Roadmap.Bytes → Bool →
    String → Nat → (Nat × Nat × Heap E.layout) → AM E [] Roadmap.Outcome
  environment : List Nat → Nat → Bool → AM E [] Roadmap.Outcome

namespace AddressStep
variable {E : Env}
open Solidity.Roadmap Solidity.Source.EM

/-- Complete address-call successor. Entry and environment edges are distinct;
refusal propagates as a new halt, separately from returned ordinary reverts. -/
def run (G : Glob E) (F : Fr) (plan : FailureExecution.RuntimePlan) (calls : AddressCalls E)
    (path : List Nat) (a : Address) (v : Word) (input : Bytes) (static : Bool) : AM E [] Outcome :=
  AM.preflight plan do
    if F.depth ≥ 1024 then return .revert []
    if F.static && v.val ≠ 0 then AM.halt (.revert [])
    match ← AM.lift (instanceAt G a) with
    | some c =>
      let m ← AM.lift mark
      let ok ← if a = F.this then AM.lift (do pure (decide (v.val ≤ ((← st).ex.world.accounts a).balance)))
        else AM.lift (do
          match (← st).ex.transfer F.this a v with
          | some ex' => modSt fun s => { s with ex := ex' }; pure true
          | none => pure false)
      if !ok then return .revert []
      calls.enter (path ++ [0]) a F.this v input (static || F.static) c (F.depth + 1) m
    | none =>
      let m ← AM.lift mark
      if v.val ≠ 0 then
        if !(← AM.lift (debit F.this v)) then return .revert []
      AM.lift (emitEvent (plan := plan) (.call a v input (static || F.static)))
      let o ← calls.environment (path ++ [1]) (F.depth + 1) (static || F.static)
      match o with
      | .revert _ => do AM.lift (rollbackTo m); pure o
      | .success _ => pure o

/-- Comparison callbacks only; the recursive interpreter must supply annotated entry. -/
def legacy (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) : AddressCalls E where
  enter _ a sender v input static c depth m := AM.lift (enterInstance G n a sender v input static c depth m plan)
  environment _ depth static := AM.lift (envLoop G n depth static plan)

theorem run_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (a : Address) (v : Word) (input : Bytes) (static : Bool) :
    run G F plan (legacy G n plan) path a v input static =
      AM.lift (callAddr G F (n + 1) a v input static plan) := by
  simp only [run, callAddr, legacy, AM.lift_preflight]
  congr 1
  repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, ExpressionStep.lift_pure, ExpressionStep.lift_halt,
        bind_assoc, pure_bind]
    | split

end AddressStep

namespace EnvironmentStep
variable {E : Env}
open Solidity.Roadmap Solidity.Source.EM

/-- Complete environment successor, preserving answers, credit, reentry and
reentered-event order. Only recursive entry and continuation use callbacks. -/
def run (G : Glob E) (plan : FailureExecution.RuntimePlan) (calls : AddressCalls E)
    (path : List Nat) (depth : Nat) (pstatic : Bool) : AM E [] Outcome := do
  match G.callee (← AM.lift st).events with
  | .answer o => do
    AM.lift (emitEvent (plan := plan) (.answer o none))
    pure o
  | .credit t v => do
    AM.lift (emitEvent (plan := plan) (.credit t v))
    if (← AM.lift (instanceAt G t)).isSome then AM.lift (credit t v)
    calls.environment (path ++ [0]) depth pstatic
  | .reenter t sender v input static => do
    AM.lift (emitEvent (plan := plan) (.reenter t sender v input static))
    let o ← if depth ≥ 1024 || (pstatic && v.val ≠ 0) then pure (.revert []) else
      match ← AM.lift (instanceAt G t) with
      | some c => do
        let m ← AM.lift mark
        AM.lift (credit t v)
        calls.enter (path ++ [1]) t sender v input (static || pstatic) c (depth + 1) m
      | none => pure (.revert [])
    AM.lift (emitEvent (plan := plan) (.reentered o))
    calls.environment (path ++ [2]) depth pstatic

theorem run_legacy (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (depth : Nat) (pstatic : Bool) :
    run G plan (AddressStep.legacy G n plan) path depth pstatic =
      AM.lift (envLoop G (n + 1) depth pstatic plan) := by
  simp only [run, envLoop, AddressStep.legacy]
  repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, ExpressionStep.lift_pure, bind_assoc, pure_bind]
    | split

end EnvironmentStep

namespace AM
variable {E : Env} {Γ : RCtx} {α : Type}

/-- Source resource-frame ordering, with refusal outside ordinary catch cleanup.
A refusal retains the actual interrupted frame state rather than pretending that
leaveFrame ran. Ordinary success/failure cleanup remains exactly Source's. -/
def frame (plan : FailureExecution.RuntimePlan) (body : AM E Γ α) : AM E Γ α :=
  match plan with
  | none => body
  | some points => do
    lift (FailureExecution.check plan)
    lift (EM.modSt fun s => { s with resource := s.resource.enterFrame points })
    let result ← attempt do
      lift (FailureExecution.check plan)
      let value ← body
      lift (FailureExecution.check plan)
      pure value
    lift (EM.modSt fun s => { s with resource := s.resource.leaveFrame })
    match result with
    | .ok value => pure value
    | .error why => halt why

theorem lift_frame (plan : FailureExecution.RuntimePlan) (body : Solidity.Source.EM E Γ α) :
    lift (FailureExecution.frame plan body) = frame plan (lift body) := by
  cases plan with
  | none => rfl
  | some points =>
    simp only [frame, FailureExecution.frame, lift_bind, lift_attempt, ExpressionStep.lift_pure]
    repeat' first
      | rfl
      | apply ArgumentStep.bind_congr
      | intro result
      | cases result

end AM

namespace EntryStep
variable {E : Env}
open Solidity.Roadmap Solidity.Source.EM

/-- Complete instance-entry successor. The callback receives the actual new
frame, including calldata and Source defaults. Refusal propagates before ordinary
heap restoration/rollback; its receipt still records the interrupted context. -/
def run (plan : FailureExecution.RuntimePlan)
    (dispatch : List Nat → Fr → Bytes → AM E [] Bytes) (path : List Nat)
    (a sender : Address) (v : Word) (input : Bytes) (static : Bool)
    (c : String) (depth : Nat) (m : Nat × Nat × Heap E.layout) : AM E [] Outcome := do
  let F' : Fr := { this := a, sender := sender, value := v, static := static, contract := c, depth := depth, cd := input }
  AM.lift (modSt fun s => { s with heap := Heap.empty })
  let r ← AM.attempt (AM.frame plan (dispatch (path ++ [0]) F' input))
  AM.lift (modSt fun s => { s with heap := m.2.2 })
  match r with
  | .ok data => AM.preflight plan (pure (.success data))
  | .error (.revert data) => do
    AM.lift (rollbackTo m)
    AM.preflight plan (pure (.revert data))
  | .error h => AM.halt h

/-- Exact ordinary behavior at every plan; callbacks here are comparison only. -/
theorem run_legacy (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (a sender : Address) (v : Word) (input : Bytes) (static : Bool)
    (c : String) (depth : Nat) (m : Nat × Nat × Heap E.layout) :
    run plan (fun _ F input => AM.lift (Solidity.Source.dispatch G F n input plan))
      path a sender v input static c depth m =
      AM.lift (enterInstance G (n + 1) a sender v input static c depth m plan) := by
  cases plan <;> simp only [run, enterInstance, AM.frame, AM.lift_bind, AM.lift_attempt,
    AM.lift_frame, AM.lift_preflight, ExpressionStep.lift_pure]
  all_goals repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro result
    | split
    | simp_all only [AM.lift_bind, AM.lift_preflight, ExpressionStep.lift_pure,
        ExpressionStep.lift_halt]
  all_goals simp_all
  all_goals grind

end EntryStep

/-- Dispatch retains lookup identity so the interpreter can select Program.body
without guessing from erased body data. Frame/calldata are captured independently. -/
structure DispatchCalls {E : Env} (G : Glob E) where
  expression : List Nat → Decl → {τ : STy} → RExpr E [] τ → AM E [] (RVal E.layout τ)
  internal : List Nat → Decl → {ps : List STy} → Vals E.layout ps → (rs : List STy) → AM E [] (RVal E.layout (.ret rs))
  body : (path : List Nat) → (d : Decl) → (b : RBody E) → G.prog.body d = some b →
    Locals E.layout b.locals → AM E [] (Locals E.layout b.locals)

namespace DispatchStep
variable {E : Env}
open Solidity.Roadmap Solidity.Source.EM

/-- Complete dispatch successor, including getter and special-function paths.
The callback receives proof of the actual body lookup, with no domain restriction. -/
def run (G : Glob E) (F : Fr) (n : Nat) (calls : DispatchCalls G)
    (path : List Nat) (input : Bytes) : AM E [] Bytes := do
  match G.pickFn F input, input.isEmpty with
  | some d, false =>
    match d.fnSig E with
    | some (ps, rs) =>
      if F.value.val ≠ 0 && d.fnMut != some .payable then AM.halt (.revert [])
      if input.length < 4 + 32 * ps.length then AM.halt (.revert [])
      let vs ← AM.lift (decodeArgs (input.drop 4) ps 0)
      let (r, _) ← AM.sub (L0 E) (calls.internal (path ++ [0]) d vs rs)
      AM.lift (encodeVals F n false (← AM.lift (EM.lift (unRet rs r))))
    | none => AM.halt (.stuck "signature")
  | _, _ =>
    match G.pickGetter F input with
    | some (d, ps, r) =>
      if F.value.val ≠ 0 then AM.halt (.revert [])
      if input.length < 4 + 32 * ps.length then AM.halt (.revert [])
      if !((r :: ps).all STy.isValueTy) then AM.halt (.stuck "getter of this type is not modelled")
      match d.varTy E, G.prog.consts d with
      | _, some ri => do
        let (v, _) ← AM.sub (L0 E) (calls.expression (path ++ [1]) d ri.e)
        if h : ri.τ = r then AM.lift (encodeVals F n false (.cons (h ▸ v) .nil))
        else AM.halt (.stuck "getter type")
      | some τ, none => do
        let (p, ρ) ← AM.lift (getterPath F n (input.drop 4) τ d.path 0)
        let v ← AM.lift (readAt F p ρ)
        AM.lift (encodeVals F n false (.cons (.val v) .nil))
      | none, none => AM.halt (.stuck "getter type")
    | none =>
      let special := if input.isEmpty then (E.special F.contract .receive).orElse fun _ => E.special F.contract .fallback
        else E.special F.contract .fallback
      match special with
      | some d =>
        if F.value.val ≠ 0 && !d.specialPayable then AM.halt (.revert [])
        match hb : G.prog.body d with
        | some b =>
          if h : b.locals = [] then
            let _ ← calls.body (path ++ [2]) d b hb (h ▸ L0 E)
            pure []
          else if h' : b.locals = [.bytes .memory, .bytes .calldata] then
            let out ← AM.lift (zeroVals n [.bytes .memory])
            let cd : Vals E.layout [.bytes .calldata] := .cons (.cdRef rfl 0 input.length) .nil
            let l' ← calls.body (path ++ [2]) d b hb (h' ▸ out.onto (cd.onto (L0 E)))
            match ← AM.lift (EM.lift (retVals l' 0 [.bytes .memory])) with
            | .cons r .nil => AM.lift (bytesOfRV F n r)
          else AM.halt (.stuck "fallback with this signature is not modelled")
        | none => AM.halt (.stuck "special function without a body")
      | none => AM.halt (.revert [])

/-- Comparison-only callbacks use the exact legacy default calldata knowledge. -/
def legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan) : DispatchCalls G where
  expression _ _ {τ} e := AM.lift (evalE G F n e plan true)
  internal _ d {ps} vs rs := AM.lift (callInternal G F n d vs rs plan true)
  body _ _ b _ locals := AM.lift (runMods G F n b b.mods locals plan true)

local macro "dispatch_legacy_go" : tactic => `(tactic|
  (repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, AM.lift_sub, ExpressionStep.lift_pure,
        ExpressionStep.lift_halt, bind_assoc, pure_bind]
    | split
   all_goals simp_all))

private theorem legacy_named (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (input : Bytes) (d : Decl)
    (fn : G.pickFn F input = some d) (nonempty : input.isEmpty = false) :
    run G F n (legacy G F n plan) path input = AM.lift (dispatch G F (n + 1) input plan) := by
  simp only [run, dispatch, legacy, fn, nonempty]
  dispatch_legacy_go

private theorem legacy_getter_absent (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (input : Bytes) (d : Decl) (ps : List STy) (r : STy)
    (absent : G.pickFn F input = none) (getter : G.pickGetter F input = some (d, ps, r)) :
    run G F n (legacy G F n plan) path input = AM.lift (dispatch G F (n + 1) input plan) := by
  simp only [run, dispatch, legacy, absent, getter]
  dispatch_legacy_go

private theorem legacy_getter_empty (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (input : Bytes) (d fd : Decl) (ps : List STy) (r : STy)
    (fn : G.pickFn F input = some fd) (empty : input.isEmpty = true)
    (getter : G.pickGetter F input = some (d, ps, r)) :
    run G F n (legacy G F n plan) path input = AM.lift (dispatch G F (n + 1) input plan) := by
  simp only [run, dispatch, legacy, empty, fn, getter]
  dispatch_legacy_go

private theorem legacy_getter (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (input : Bytes) (d : Decl) (ps : List STy) (r : STy)
    (skip : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = some (d, ps, r)) :
    run G F n (legacy G F n plan) path input = AM.lift (dispatch G F (n + 1) input plan) := by
  rcases skip with absent | empty
  · exact legacy_getter_absent G F n plan path input d ps r absent getter
  · cases fn : G.pickFn F input with
    | none => exact legacy_getter_absent G F n plan path input d ps r fn getter
    | some fd => exact legacy_getter_empty G F n plan path input d fd ps r fn empty getter

private theorem legacy_special (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (input : Bytes)
    (skip : G.pickFn F input = none ∨ input.isEmpty = true)
    (getter : G.pickGetter F input = none) :
    run G F n (legacy G F n plan) path input = AM.lift (dispatch G F (n + 1) input plan) := by
  rcases skip with absent | empty
  · simp only [run, dispatch, legacy, absent, getter]
    dispatch_legacy_go
  · cases fn : G.pickFn F input <;> simp only [run, dispatch, legacy, empty, fn, getter]
    all_goals dispatch_legacy_go

theorem run_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (input : Bytes) :
    run G F n (legacy G F n plan) path input = AM.lift (dispatch G F (n + 1) input plan) := by
  by_cases skip : G.pickFn F input = none ∨ input.isEmpty = true
  · cases hg : G.pickGetter F input with
    | none => exact legacy_special G F n plan path input skip hg
    | some getter =>
      rcases getter with ⟨d, ps, r⟩
      exact legacy_getter G F n plan path input d ps r skip hg
  · cases hf : G.pickFn F input with
    | none => exact False.elim (skip (.inl hf))
    | some d =>
      have hi : input.isEmpty = false := by cases h : input.isEmpty <;> simp_all
      exact legacy_named G F n plan path input d hf hi

end DispatchStep

/-- Body entry retains the actual dispatched declaration, lookup proof, frame
and calldata knowledge. It is not a body-existence premise on Source programs. -/
abbrev BodyCall {E : Env} (G : Glob E) :=
  List Nat → Fr → Bool → (d : Decl) → (b : RBody E) → G.prog.body d = some b →
    Locals E.layout b.locals → AM E [] (Locals E.layout b.locals)

namespace InternalStep
variable {E : Env}
open Solidity.Source.EM

def run (G : Glob E) (F : Fr) (n : Nat) (known : Bool) (body : BodyCall G)
    (path : List Nat) (d : Decl) {ps : List STy} (vs : Vals E.layout ps)
    (rs : List STy) : AM E [] (RVal E.layout (.ret rs)) := do
  match hb : G.prog.body (G.dispatchFn F.contract d) with
  | none => AM.halt (.stuck "function without a body")
  | some b =>
    let rv ← AM.lift (zeroVals n rs)
    let l0 := rv.onto (vs.onto (L0 E))
    if h : rs.reverseAux (ps.reverseAux []) = b.locals then
      let l' ← body (path ++ [0]) { F with checked := true } known (G.dispatchFn F.contract d) b hb (h ▸ l0)
      let out ← AM.lift (EM.lift (retVals l' 0 rs))
      pure (mkRet rs out)
    else AM.halt (.stuck "call frame")

/-- Only the comparison factory invokes the old modifier evaluator. -/
def legacy (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) : BodyCall G :=
  fun _ F known _ b _ locals => AM.lift (runMods G F n b b.mods locals plan known)

theorem run_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) (d : Decl) {ps : List STy} (vs : Vals E.layout ps) (rs : List STy) :
    run G F n known (legacy G n plan) path d vs rs =
      AM.lift (callInternal G F (n + 1) d vs rs plan known) := by
  simp only [run, callInternal, legacy]
  repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, ExpressionStep.lift_pure, ExpressionStep.lift_halt]
    | split
  all_goals simp_all

end InternalStep

/-- A library call supplies its actual frame and calldata knowledge to internal
entry. This callback is closed by the interpreter, not by a legacy fallback. -/
abbrev LibraryInternal (E : Env) := List Nat → Fr → Bool → Decl → {ps : List STy} →
  Vals E.layout ps → (rs : List STy) → AM E [] (RVal E.layout (.ret rs))

namespace LibraryStep
variable {E : Env}
open Solidity.Roadmap Solidity.Source.EM

def run (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (internal : LibraryInternal E) (path : List Nat) (d : Decl) {ps : List STy}
    (values : Vals E.layout ps) (rs : List STy) : AM E [] (Except Bytes (Vals E.layout rs)) :=
  AM.preflight plan do
    if F.depth ≥ 1024 then return .error []
    if !libraryBoundary ps rs then AM.halt (.stuck "unsupported library ABI boundary")
    let known := ps.all STy.isValue
    let input ← if known then do
        let encoded ← AM.lift (encodeVals F n false values.toR)
        pure (G.selector (sigOf E.layout d.name ps) ++ encoded)
      else pure []
    let saved ← AM.lift mark
    AM.lift (modSt fun state => { state with heap := Heap.empty })
    let result ← AM.attempt (AM.frame plan (internal (path ++ [0])
      { F with cd := input, depth := F.depth + 1 } known d values rs))
    AM.lift (modSt fun state => { state with heap := saved.2.2 })
    match result with
    | .ok value => do
      let raw ← AM.lift (EM.lift (unRet rs value))
      let values ← AM.lift (EM.lift raw.toVals)
      AM.preflight plan (pure (.ok values))
    | .error (.revert data) => do
      AM.lift (rollbackTo saved)
      AM.preflight plan (pure (.error data))
    | .error other => AM.halt other

def legacy (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) : LibraryInternal E :=
  fun _ F known d _ values rs => AM.lift (callInternal G F n d values rs plan known)

private theorem lift_selectedFrame {Γ : RCtx} {α : Type}
    (plan : FailureExecution.RuntimePlan) (body : Solidity.Source.EM E Γ α) :
    AM.lift (match plan with | none => body | some _ => FailureExecution.frame plan body) =
      AM.frame plan (AM.lift body) := by
  cases plan with
  | none => rfl
  | some points => exact AM.lift_frame _ _

theorem run_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (d : Decl) {ps : List STy} (values : Vals E.layout ps) (rs : List STy) :
    run G F n plan (legacy G n plan) path d values rs =
      AM.lift (callLibrary G F (n + 1) d values rs plan) := by
  simp only [run, callLibrary, legacy, AM.lift_preflight]
  congr 1
  repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, AM.lift_attempt, lift_selectedFrame, AM.lift_frame, AM.lift_preflight, AM.preflight,
        ExpressionStep.lift_pure, ExpressionStep.lift_halt, bind_assoc, pure_bind]
    | split
  all_goals grind

end LibraryStep

def Continuation.erase {E : Env} (cont : Continuation E) : Solidity.Source.Ph E :=
  ⟨cont.body, cont.rest, cont.orig⟩

/-- Every old placeholder embeds, independently of program lookup or modifier lists. -/
def Continuation.ofSource {E : Env} (ph : Solidity.Source.Ph E)
    (bodyPath modsPath : List Nat) (calls : List Decl) : Continuation E :=
  ⟨ph.body, Body.legacy ph.body, ph.rest, ph.orig, bodyPath, modsPath, calls⟩

theorem Continuation.erase_ofSource {E : Env} (ph : Solidity.Source.Ph E)
    (bodyPath modsPath : List Nat) (calls : List Decl) :
    (Continuation.ofSource ph bodyPath modsPath calls).erase = ph := rfl

abbrev Resume (E : Env) := (cont : Continuation E) → Locals E.layout cont.body.locals →
  AM E [] (Locals E.layout cont.body.locals)

namespace PlaceholderStep
variable {E : Env} {Γ : RCtx}
open Solidity.Source.EM

/-- Resume the retained decoration and remaining modifiers. The caller's item
path cannot replace the continuation's structural origin or active context. -/
def run (pipeline : Roadmap.Pipeline) (n : Nat) (resume : Resume E)
    (ph : Option (Continuation E)) (locals : Locals E.layout Γ) : AM E [] (Out E.layout Γ Γ) := do
  match ph with
  | none => AM.halt (.stuck "placeholder outside a modifier")
  | some ph =>
    let ⟨Γf, lf⟩ := (← AM.lift st).fnLocals
    if h : Γf = ph.body.locals then
      let cur : Locals E.layout ph.body.locals := h ▸ lf
      let lin ← match pipeline with
        | .legacy => pure cur
        | .viaIR => AM.lift (zeroInner n ph.body.rs.length ph.orig)
      let lout ← resume ph lin
      AM.lift (modSt fun s => { s with fnLocals := ⟨_, lout⟩ })
      pure (.normal locals)
    else AM.halt (.stuck "placeholder frame")

def legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) : Resume E :=
  fun ph locals => AM.lift (runMods G F n ph.body ph.rest locals plan known)

/-- Comparison callbacks preserve arbitrary retained continuations through
projection; this does not execute annotations with legacy callbacks. -/
theorem run_erased (G : Glob E) (F : Fr) (n nps : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (ph : Option (Continuation E)) (locals : Locals E.layout Γ)
    (R : List STy) (k : SCtx) :
    run G.pipeline n (legacy G F n plan known) ph locals =
      AM.lift (execS G F (n + 1) nps (ph.map Continuation.erase)
        (R := R) (M := true) (k := k) (.placeholder rfl) locals plan known) := by
  cases ph <;> simp only [run, execS, Option.map, Continuation.erase, legacy]
  all_goals repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, ExpressionStep.lift_pure, ExpressionStep.lift_halt]
    | split
  all_goals grind

theorem run_legacy (G : Glob E) (F : Fr) (n nps : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (ph : Option (Solidity.Source.Ph E)) (bodyPath modsPath : List Nat)
    (calls : List Decl) (locals : Locals E.layout Γ) (R : List STy) (k : SCtx) :
    run G.pipeline n (legacy G F n plan known)
      (ph.map (fun p => Continuation.ofSource p bodyPath modsPath calls)) locals =
      AM.lift (execS G F (n + 1) nps ph (R := R) (M := true) (k := k) (.placeholder rfl) locals plan known) := by
  rw [run_erased]
  cases ph with
  | none => rfl
  | some ph => simp only [Option.map, Continuation.erase_ofSource]

end PlaceholderStep

/-- Open predecessor operations retain decorations across modifier entry. -/
structure ModifierCalls (E : Env) where
  arguments : {Γ : RCtx} → {τs : List STy} → List Nat → RConvArgs E Γ τs →
    AM E Γ (Vals E.layout τs)
  items : {R : List STy} → {M : Bool} → {k : SCtx} → {Γ Δ : RCtx} →
    List Nat → List Decl → Nat → Option (Continuation E) → Items E R M k Γ Δ →
    Locals E.layout Γ → AM E [] (Out E.layout Γ Δ)

namespace ModifierStep
variable {E : Env}
open Solidity.Source.EM

/-- Arguments execute in the caller before modifier lookup and entry. Refusal
interrupts the modifier without restoring its interrupted function-local state. -/
def run (G : Glob E) (F : Fr) (program : Program G.prog) (ops : ModifierCalls E)
    (b : RBody E) (decorated : Body b) (mods : List (RModInv E b.locals))
    (locals : Locals E.layout b.locals) (bodyPath modsPath : List Nat) (calls : List Decl) :
    AM E [] (Locals E.layout b.locals) := do
  match mods with
  | [] =>
    match ← ops.items bodyPath calls b.ps.length none decorated.items locals with
    | .normal next => AM.lift (EM.lift (next.restore _))
    | .ret next => pure next
    | _ => AM.halt (.stuck "break outside a loop")
  | m :: rest =>
    let (vs, l1) ← AM.sub locals (ops.arguments (modsPath ++ [0, 0]) m.args)
    match hb : G.prog.body (G.dispatchMod F.contract m.modifier) with
    | none => AM.halt (.stuck "modifier without a body")
    | some mb =>
      let ml := vs.onto (L0 E)
      if h : m.ps.reverseAux [] = mb.locals then
        let saved := (← AM.lift st).fnLocals
        AM.lift (modSt fun s => { s with fnLocals := ⟨_, l1⟩ })
        let active := calls ++ [G.dispatchMod F.contract m.modifier]
        let cont : Continuation E := ⟨b, decorated, rest, l1, bodyPath, modsPath ++ [1], active⟩
        let r ← AM.attempt (ops.items (modsPath ++ [0, 1]) active mb.ps.length (some cont)
          (program.body _ mb hb).items (h ▸ ml))
        let ⟨Γf, lf⟩ := (← AM.lift st).fnLocals
        AM.lift (modSt fun s => { s with fnLocals := saved })
        if let .error hl := r then AM.halt hl
        if e : Γf = b.locals then pure (e ▸ lf) else AM.halt (.stuck "modifier frame")
      else AM.halt (.stuck "modifier parameters")

def legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) : ModifierCalls E where
  arguments _ args := AM.lift (evalConvArgs G F n args plan known)
  items _ _ nps ph items locals :=
    AM.lift (execItems G F n nps (ph.map Continuation.erase) items.erase locals plan known)

theorem run_legacy (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (b : RBody E) (mods : List (RModInv E b.locals))
    (locals : Locals E.layout b.locals) (bodyPath modsPath : List Nat) (calls : List Decl) :
    run G F (Program.legacy G.prog) (legacy G F n plan known) b (Body.legacy b)
      mods locals bodyPath modsPath calls = AM.lift (runMods G F (n + 1) b mods locals plan known) := by
  cases mods <;> simp only [run, runMods, legacy, Program.legacy, Body.legacy,
    Items.erase, Option.map, Continuation.erase]
  all_goals repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, AM.lift_sub, AM.lift_attempt,
        ExpressionStep.lift_pure, ExpressionStep.lift_halt]
    | split
  all_goals grind

end ModifierStep

theorem Stmt.erase_legacy {E R M k Γ Δ} (s : RStmt E R M k Γ Δ) :
    (Stmt.legacy s).erase = s := rfl

theorem Items.erase_legacy {E R M k Γ Δ} (items : RItems E R M k Γ Δ) :
    (Items.legacy items).erase = items := rfl

/-- Actual frame, structural origin and active declarations reach each child. -/
structure BlockCalls (E : Env) where
  expression : {Γ : RCtx} → {τ : STy} → Fr → List Nat → List Decl → RExpr E Γ τ → AM E Γ (RVal E.layout τ)
  statement : {R : List STy} → {M : Bool} → {k : SCtx} → {Γ Δ : RCtx} →
    Fr → List Nat → List Decl → Nat → Option (Continuation E) → Stmt E R M k Γ Δ →
    Locals E.layout Γ → AM E [] (Out E.layout Γ Δ)

structure ItemsCalls (E : Env) extends BlockCalls E where
  items : {R : List STy} → {M : Bool} → {k : SCtx} → {Γ Δ : RCtx} →
    Fr → List Nat → List Decl → Nat → Option (Continuation E) → Items E R M k Γ Δ →
    Locals E.layout Γ → AM E [] (Out E.layout Γ Δ)

namespace BlockCalls
variable {E : Env}

/-- Comparison factory only; the closed interpreter must supply decorated calls. -/
def legacy (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) : BlockCalls E where
  expression F _ _ e := AM.lift (evalE G F n e plan known)
  statement F _ _ nps ph stmt locals :=
    AM.lift (execS G F n nps (ph.map Continuation.erase) stmt.erase locals plan known)

def boolean (ops : BlockCalls E) (F : Fr) (path : List Nat) (calls : List Decl)
    {Γ : RCtx} (e : RExpr E Γ .bool) : AM E Γ Bool := do
  let .bool value ← AM.lift (getV (← ops.expression F path calls e))
  pure value

end BlockCalls

namespace ItemsStep
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}
open Solidity.Source.EM

def stmt (ops : ItemsCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (first : Stmt E R M k Γ Δ)
    (rest : Items E R M k Δ Θ) (locals : Locals E.layout Γ) : AM E [] (Out E.layout Γ Θ) := do
  match ← ops.statement F (path ++ [0]) calls nps ph first locals with
  | .normal next => AM.lift (EM.lift ((← ops.items F (path ++ [1]) calls nps ph rest next).up _))
  | .brk next => pure (.brk next)
  | .cont next => pure (.cont next)
  | .ret next => pure (.ret next)

def unchecked (ops : ItemsCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) {lp : Bool} (inner : Items E R M ⟨lp, true⟩ Γ Δ)
    (rest : Items E R M ⟨lp, false⟩ Γ Θ) (locals : Locals E.layout Γ) : AM E [] (Out E.layout Γ Θ) := do
  match ← ops.items { F with checked := false } (path ++ [0]) calls nps ph inner locals with
  | .normal next => ops.items F (path ++ [1]) calls nps ph rest (← AM.lift (EM.lift (next.restore _)))
  | .brk next => pure (.brk next)
  | .cont next => pure (.cont next)
  | .ret next => pure (.ret next)

/-- A legacy wrapper is exposed at this horizon, without delegating the whole
old item tree or charging an extra predecessor step. Refusal captures its actual
item site before local unwinding; true guards pass their changed locals onward. -/
def run (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (ops : ItemsCalls E)
    (path : List Nat) (calls : List Decl) (items : Items E R M k Γ Δ)
    (locals : Locals E.layout Γ) : AM E [] (Out E.layout Γ Δ) := do
  match items with
  | .legacy old => match old with
    | .nil => pure (.normal locals)
    | .stmt first rest => stmt ops F nps ph path calls (.legacy first) (.legacy rest) locals
    | .unchecked inner rest => unchecked ops F nps ph path calls (.legacy inner) (.legacy rest) locals
  | .nil => pure (.normal locals)
  | .stmt first rest => stmt ops F nps ph path calls first rest locals
  | .unchecked inner rest => unchecked ops F nps ph path calls inner rest locals
  | .assume guard next =>
    let point : Point E Γ := ⟨.items guard next, path, calls, G, F, nps,
      ph.map Continuation.erase, plan, known⟩
    let (_, after) ← AM.sub locals (AM.check (ops.toBlockCalls.boolean F (path ++ [0]) calls) point)
    ops.items F (path ++ [1]) calls nps ph next after

def legacy (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) : ItemsCalls E where
  toBlockCalls := BlockCalls.legacy G n plan known
  items F _ _ nps ph items locals :=
    AM.lift (execItems G F n nps (ph.map Continuation.erase) items.erase locals plan known)

theorem run_legacy (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) (calls : List Decl)
    (items : RItems E R M k Γ Δ) (locals : Locals E.layout Γ) :
    run G F nps ph plan known (legacy G n plan known) path calls (.legacy items) locals =
      AM.lift (execItems G F (n + 1) nps (ph.map Continuation.erase) items locals plan known) := by
  cases items <;> simp only [run, stmt, unchecked, execItems, legacy, BlockCalls.legacy, Items.erase_legacy, Stmt.erase_legacy]
  all_goals repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, ExpressionStep.lift_pure, ExpressionStep.lift_halt]
    | split

end ItemsStep

structure ForCalls (E : Env) extends BlockCalls E where
  loop : {R : List STy} → {M u : Bool} → {Γ Δ : RCtx} → Fr → List Nat → List Decl →
    Nat → Option (Continuation E) → ROptBool E Γ → ROptExpr E Γ → Stmt E R M ⟨true, u⟩ Γ Δ →
    Locals E.layout Γ → AM E [] (Out E.layout Γ Γ)

namespace ForStep
variable {E : Env} {R : List STy} {M u : Bool} {Γ Δ : RCtx}
open Solidity.Source.EM

/-- Repeated iterations reuse the loop's structural path. Condition, body and
post execute in Source order, each retaining the locals produced by its predecessor. -/
def run (ops : ForCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : Stmt E R M ⟨true, u⟩ Γ Δ) (locals : Locals E.layout Γ) : AM E [] (Out E.layout Γ Γ) := do
  let (go, l1) ← match cond with
    | .none => pure (true, locals)
    | .some e => do
      let (cv, l1) ← AM.sub locals (ops.expression F (path ++ [0]) calls e)
      match ← AM.lift (getV cv) with
      | .bool b => pure (b, l1)
  if !go then return .normal l1
  let l2 ← match ← ops.statement F (path ++ [1]) calls nps ph body l1 with
    | .normal next => AM.lift (EM.lift (next.restore _))
    | .cont next => pure next
    | .brk next => return .normal next
    | .ret next => return .ret next
  let l3 ← match post with
    | .none => pure l2
    | .some e => do pure (← AM.sub l2 (ops.expression F (path ++ [2]) calls e)).2
  ops.loop F path calls nps ph cond post body l3

def legacy (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) : ForCalls E where
  toBlockCalls := BlockCalls.legacy G n plan known
  loop F _ _ nps ph cond post body locals :=
    AM.lift (forIter G F n nps (ph.map Continuation.erase) cond post body.erase locals plan known)

theorem run_legacy (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) (calls : List Decl)
    (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : RStmt E R M ⟨true, u⟩ Γ Δ)
    (locals : Locals E.layout Γ) :
    run (legacy G n plan known) F nps ph path calls cond post (.legacy body) locals =
      AM.lift (forIter G F (n + 1) nps (ph.map Continuation.erase) cond post body locals plan known) := by
  simp only [run, forIter, legacy, BlockCalls.legacy, Stmt.erase_legacy]
  repeat' first
    | rfl
    | apply ArgumentStep.bind_congr
    | intro value
    | simp_all only [AM.lift_bind, AM.lift_sub, ExpressionStep.lift_pure, ExpressionStep.lift_halt, bind_assoc, pure_bind]
    | split

end ForStep

end Solidity.Source.AssumptionV2
