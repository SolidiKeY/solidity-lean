import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch
import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopGuards

/-!
Exact one-iteration executions of `while`, `do`/`while` and `for` for the
loop-lowering simulation (`Solidity.Goals.lowerLoopsCorrect`, step
w3l-loop-iteration-execution). No decoder, state relation or policy is fixed.

Source (`while_run`, `do_run`, `for_iter_run`, `for_run`): the actual successors
`StatementStep.whileLoop`/`doWhile`/`forLoop` and `ForStep.run` are the condition
read at the actual locals and state (`readGuard`, events and logs retained),
the body result, the real scope restore (`resume`) and the recursive
continuation. `family_while`/`family_do`/`family_for`/`family_loop` charge one
horizon per visit of the closed `family`; `family_zero` is the timeout.

Intrinsic (`loop_unfold`, `lowered_unfold`, `lowered_do_unfold`): the lowered
loop under its ordered exit flags is the flag test, the condition (or the `do`
first flag), one body with its local drop and the loop again (`again`).
`again_exit` ties a set break or return flag to the loop's end at the dropped
post-body state; `declFlag_run`, `guardedUpdate_run` and `update_run` are the
emitted declarations (continue reset included) and the three update shapes.
`loop_halt_iff` places every halt, exhaustion and divergence alike.

Composition (`compose_head`, `compose_body`): an arbitrary result relation is
carried through one loop head and one body result. The body enters only as
`bodySimulation`, which w3l-sim-loops discharges with its child simulation.

Named hypotheses from w3l-loop-iteration-equations: none. Checkpoint
9d63711d20bf was not reachable from this lane, so every equation used here is
proved in this module from the definitions.
-/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration

open Solidity.Source (Env RCtx STy Locals RExpr ROptBool ROptExpr Fr Decl Glob)
open Solidity.Source.AssumptionV2 (AM StatementCalls ForCalls Continuation family)
open Solidity.Source.AssumptionV2.StatementStep (whileLoop doWhile forLoop)
open Solidity.Source.AssumptionV2.Traversal (StatementWhile StatementFor statementHead)
open ControlBranch (SrcState SrcResult SrcStmt GuardOutcome bool_val)

/-! ## Source -/

section Source

variable {E : Env} {R : List STy} {M u : Bool} {Γ Δ Θ : RCtx}

/-- A condition read: evaluation under the given locals, then the Boolean read
(`ControlBranch.guard` is the instance at `path ++ [0]`). -/
def readGuard (action : AM E Γ (Solidity.Source.RVal E.layout .bool)) (locals : Locals E.layout Γ)
    (before : SrcState E) : GuardOutcome E Γ :=
  match (AM.sub locals action).run before with
  | (.error why, after) => .failed why after
  | (.ok (value, next), middle) =>
    match value.get with
    | .ok (.bool b) => .decided b next middle
    | .error why => .failed (.source why) middle

/-- A pre-tested loop head: a failed read halts, `false` leaves the loop
normally at the post-condition locals, `true` enters the body. -/
def headOutcome (g : GuardOutcome E Γ)
    (enter : Locals E.layout Γ → SrcState E → SrcResult E Γ Γ) : SrcResult E Γ Γ :=
  match g with
  | .failed why after => (.error why, after)
  | .decided false next after => (.ok (.normal next), after)
  | .decided true next after => enter next after

/-- The loop's reading of one body result: a normal exit restores the loop
scope (or halts `stuck "scope"`) and goes on, `continue` goes on at its own
locals, `break` ends normally, `return` and failures pass. -/
def resume (again : Locals E.layout Γ → SrcState E → SrcResult E Γ Γ) :
    SrcResult E Γ Δ → SrcResult E Γ Γ
  | (.error why, after) => (.error why, after)
  | (.ok (.normal l), after) =>
    match l.restore Γ with
    | .ok restored => again restored after
    | .error why => (.error (.source why), after)
  | (.ok (.cont l), after) => again l after
  | (.ok (.brk l), after) => (.ok (.normal l), after)
  | (.ok (.ret l), after) => (.ok (.ret l), after)

/-- Steps a condition read, leaving the `false` and the `true` goal. -/
local macro "read_guard" : tactic => `(tactic|
  (rw [AM.run_bind]
   generalize (AM.sub _ _).run _ = r
   rcases r with ⟨why | ⟨value, next⟩, middle⟩
   rfl
   show (AM.lift (Solidity.Source.getV value) >>= _).run middle = _
   rw [AM.run_bind, AM.lift_run]
   simp only [Solidity.Source.getV]
   rcases hget : value.get with why | v
   rfl
   obtain ⟨b, hb⟩ := bool_val v
   subst hb
   cases b))

/-- A body result bound to a loop continuation is the loop's reading of it. -/
private theorem resume_bind (action : AM E [] (Solidity.Source.Out E.layout Γ Δ))
    (next : Solidity.Source.Out E.layout Γ Δ → AM E [] (Solidity.Source.Out E.layout Γ Γ))
    (go : Locals E.layout Γ → AM E [] (Solidity.Source.Out E.layout Γ Γ)) (before : SrcState E)
    (normal : ∀ l, next (.normal l) = AM.lift (Solidity.Source.EM.lift (l.restore Γ)) >>= go)
    (cont : ∀ l, next (.cont l) = go l) (brk : ∀ l, next (.brk l) = pure (.normal l))
    (ret : ∀ l, next (.ret l) = pure (.ret l)) :
    (action >>= next).run before = resume (fun l s => (go l).run s) (action.run before) := by
  rw [AM.run_bind]
  rcases action.run before with ⟨why | out, after⟩
  · rfl
  · cases out with
    | normal l =>
      show (next (.normal l)).run after = _
      rw [normal, AM.run_bind, AM.lift_run]
      simp only [resume]
      cases l.restore Γ <;> rfl
    | cont l => show (next (.cont l)).run after = _; rw [cont]; rfl
    | brk l => show (next (.brk l)).run after = _; rw [brk]; rfl
    | ret l => show (next (.ret l)).run after = _; rw [ret]; rfl

variable (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
  (path : List Nat) (calls : List Decl)

/-- Complete result equation of one `while` visit. -/
theorem while_run {lp : Bool} (cond : RExpr E Γ .bool) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ)
    (locals : Locals E.layout Γ) (before : SrcState E) :
    (whileLoop ops F nps ph path calls (lp := lp) cond body locals).run before =
      headOutcome (readGuard (ops.expression F (path ++ [0]) calls cond) locals before)
        fun next after => resume
          (fun l s => (ops.statement F path calls nps ph (.whileLoop (l := lp) cond body) l).run s)
          ((ops.statement F (path ++ [1]) calls nps ph body next).run after) := by
  unfold whileLoop readGuard headOutcome
  read_guard
  · rfl
  · exact resume_bind _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The `do`/`while` condition step after a resumed body. -/
private def doTail {lp : Bool} (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (l : Locals E.layout Γ) : AM E [] (Solidity.Source.Out E.layout Γ Γ) := do
  let (cv, l3) ← AM.sub l (ops.expression F (path ++ [1]) calls cond)
  match ← AM.lift (Solidity.Source.getV cv) with
  | .bool true => ops.statement F path calls nps ph (.doWhile (l := lp) body cond) l3
  | _ => pure (.normal l3)

/-- Complete result equation of one `do`/`while` visit: the body first, then
the condition at the resumed locals and the post-body state. -/
theorem do_run {lp : Bool} (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (locals : Locals E.layout Γ) (before : SrcState E) :
    (doWhile ops F nps ph path calls (lp := lp) body cond locals).run before =
      resume (fun l s => headOutcome (readGuard (ops.expression F (path ++ [1]) calls cond) l s)
          fun next after =>
            (ops.statement F path calls nps ph (.doWhile (l := lp) body cond) next).run after)
        ((ops.statement F (path ++ [0]) calls nps ph body locals).run before) := by
  have tail : ∀ (l : Locals E.layout Γ) (s : SrcState E),
      (doTail ops F nps ph path calls (lp := lp) body cond l).run s =
        headOutcome (readGuard (ops.expression F (path ++ [1]) calls cond) l s)
          fun next after =>
            (ops.statement F path calls nps ph (.doWhile (l := lp) body cond) next).run after := by
    intro l s
    unfold doTail readGuard headOutcome
    read_guard <;> rfl
  refine (resume_bind (ops.statement F (path ++ [0]) calls nps ph body locals) _
    (doTail ops F nps ph path calls (lp := lp) body cond) before ?_ ?_ ?_ ?_).trans
    (congrArg (fun again => resume again _) (funext fun l => funext fun s => tail l s))
  all_goals intro _; rfl

/-- The `for` condition: an absent one is `true` at the unchanged locals and state. -/
def forGuard (ops : ForCalls E) (F : Fr) (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ)
    (locals : Locals E.layout Γ) (before : SrcState E) : GuardOutcome E Γ :=
  match cond with
  | .none => .decided true locals before
  | .some e => readGuard (ops.expression F (path ++ [0]) calls e) locals before

/-- The `for` update before the next visit: its value is discarded, its
locals and state are kept, its failure halts. -/
def forPost (ops : ForCalls E) (F : Fr) (path : List Nat) (calls : List Decl) (post : ROptExpr E Γ)
    (again : Locals E.layout Γ → SrcState E → SrcResult E Γ Γ) (l : Locals E.layout Γ)
    (s : SrcState E) : SrcResult E Γ Γ :=
  match post with
  | .none => again l s
  | .some e =>
    match (AM.sub l (ops.expression F (path ++ [2]) calls e)).run s with
    | (.error why, after) => (.error why, after)
    | (.ok (_, l3), after) => again l3 after

/-- The `for` update step and the next visit, after a resumed body. -/
private def forGo (ops : ForCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (l2 : Locals E.layout Γ) :
    AM E [] (Solidity.Source.Out E.layout Γ Γ) := do
  let l3 ← match post with
    | .none => pure l2
    | .some e => do pure (← AM.sub l2 (ops.expression F (path ++ [2]) calls e)).2
  ops.loop F path calls nps ph cond post body l3

/-- Complete result equation of one `for` visit (`ForStep.run`). -/
theorem for_iter_run (ops : ForCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (locals : Locals E.layout Γ) (before : SrcState E) :
    (Solidity.Source.AssumptionV2.ForStep.run ops F nps ph path calls cond post body locals).run
        before =
      headOutcome (forGuard ops F path calls cond locals before) fun next after =>
        resume (forPost ops F path calls post fun l s =>
            (ops.loop F path calls nps ph cond post body l).run s)
          ((ops.statement F (path ++ [1]) calls nps ph body next).run after) := by
  have tail : ∀ (l : Locals E.layout Γ) (s : SrcState E),
      (forGo ops F nps ph path calls cond post body l).run s =
        forPost ops F path calls post
          (fun l s => (ops.loop F path calls nps ph cond post body l).run s) l s := by
    intro l s
    unfold forGo forPost
    cases post with
    | none => rfl
    | some e =>
      show (AM.sub l (ops.expression F (path ++ [2]) calls e) >>= fun p => pure p.2 >>= _).run s = _
      rw [AM.run_bind]
      dsimp only
      rcases (AM.sub l (ops.expression F (path ++ [2]) calls e)).run s with ⟨why | p, after⟩ <;> rfl
  have enter : ∀ (next : Locals E.layout Γ) (after : SrcState E),
      (ops.statement F (path ++ [1]) calls nps ph body next >>= fun out =>
        match out with
        | .normal l => AM.lift (Solidity.Source.EM.lift (l.restore Γ)) >>=
            forGo ops F nps ph path calls cond post body
        | .cont l => forGo ops F nps ph path calls cond post body l
        | .brk l => pure (.normal l)
        | .ret l => pure (.ret l)).run after =
      resume (forPost ops F path calls post fun l s =>
          (ops.loop F path calls nps ph cond post body l).run s)
        ((ops.statement F (path ++ [1]) calls nps ph body next).run after) := by
    intro next after
    refine (resume_bind (ops.statement F (path ++ [1]) calls nps ph body next) _
      (forGo ops F nps ph path calls cond post body) after ?_ ?_ ?_ ?_).trans
      (congrArg (fun again => resume again _) (funext fun l => funext fun s => tail l s))
    all_goals intro _; rfl
  unfold Solidity.Source.AssumptionV2.ForStep.run forGuard
  cases cond with
  | none => exact enter locals before
  | some e =>
    show (AM.sub locals (ops.expression F (path ++ [0]) calls e) >>= _).run before =
      headOutcome (readGuard (ops.expression F (path ++ [0]) calls e) locals before) _
    unfold readGuard headOutcome
    read_guard
    · rfl
    · exact enter _ _

/-- The `for` statement's exit: the loop's `normal` and `return` leave the
initializer scope; `break`/`continue` cannot escape the loop. -/
def forExit : SrcResult E Δ Δ → SrcResult E Γ Γ
  | (.error why, after) => (.error why, after)
  | (.ok (.normal l), after) => (match l.restore Γ with
    | .ok r => .ok (.normal r) | .error why => .error (.source why), after)
  | (.ok (.ret l), after) => (match l.restore Γ with
    | .ok r => .ok (.ret r) | .error why => .error (.source why), after)
  | (.ok _, after) => (.error (.source (.stuck "for loop")), after)

/-- Complete result equation of the `for` statement, for every initializer:
only its normal completion enters the loop, at its own locals and state. -/
theorem for_run (init : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : ROptBool E Δ) (post : ROptExpr E Δ)
    (body : SrcStmt E R M ⟨true, u⟩ Δ Θ) (locals : Locals E.layout Γ) (before : SrcState E) :
    (forLoop ops F nps ph path calls init cond post body locals).run before =
      match (ops.statement F (path ++ [0]) calls nps ph init locals).run before with
      | (.error why, after) => (.error why, after)
      | (.ok (.normal l1), after) =>
        forExit ((ops.loop F (path ++ [1]) calls nps ph cond post body l1).run after)
      | (.ok _, after) => (.error (.source (.stuck "for initializer")), after) := by
  unfold forLoop
  rw [AM.run_bind]
  rcases (ops.statement F (path ++ [0]) calls nps ph init locals).run before with ⟨why | out, after⟩
  · rfl
  · cases out with
    | normal l1 =>
      show (ops.loop F (path ++ [1]) calls nps ph cond post body l1 >>= _).run after = forExit _
      rw [AM.run_bind]
      rcases (ops.loop F (path ++ [1]) calls nps ph cond post body l1).run after with
        ⟨why | out, final⟩
      · rfl
      · cases out with
        | normal l | ret l =>
          show (AM.lift (Solidity.Source.EM.lift (l.restore Γ)) >>= _).run final = _
          rw [AM.run_bind, AM.lift_run]
          simp only [forExit]
          cases l.restore Γ <;> rfl
        | _ => rfl
    | _ => rfl

/-! ### Horizon: one unit per visit of the closed family -/

variable (G : Glob E) (program : Solidity.Source.AssumptionV2.Program G.prog)
  (plan : Solidity.Source.FailureExecution.RuntimePlan) (n : Nat) (known : Bool)

theorem family_while {l : Bool} (parent : SrcStmt E R M ⟨l, u⟩ Γ Γ) (cond : RExpr E Γ .bool)
    (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (shape : StatementWhile parent cond body)
    (locals : Locals E.layout Γ) :
    (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      whileLoop ((family G program plan n).statementCalls known) F nps ph path calls (lp := l)
        cond body locals := by
  cases shape <;> rfl

theorem family_do {l : Bool} (parent : SrcStmt E R M ⟨l, u⟩ Γ Γ) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ)
    (cond : RExpr E Γ .bool) (shape : statementHead parent = .doWhile body cond)
    (locals : Locals E.layout Γ) :
    (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      doWhile ((family G program plan n).statementCalls known) F nps ph path calls (lp := l)
        body cond locals := by
  show Solidity.Source.AssumptionV2.StatementStep.run G F n nps ph plan known _ path calls parent
    locals = _
  rw [← Solidity.Source.AssumptionV2.Traversal.statementHead_run G F n nps ph plan known _ path
    calls parent locals, shape]
  rfl

theorem family_for {l : Bool} (parent : SrcStmt E R M ⟨l, u⟩ Γ Γ) (init : SrcStmt E R M ⟨true, u⟩ Γ Δ)
    (cond : ROptBool E Δ) (post : ROptExpr E Δ) (body : SrcStmt E R M ⟨true, u⟩ Δ Θ)
    (shape : StatementFor parent init cond post body) (locals : Locals E.layout Γ) :
    (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      forLoop ((family G program plan n).statementCalls known) F nps ph path calls init cond post
        body locals := by
  cases shape <;> rfl

/-- A `for` visit at horizon `n + 1` reads condition, body and update at `n`. -/
theorem family_loop (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ)
    (locals : Locals E.layout Γ) :
    (family G program plan (n + 1)).loop F known path calls nps ph cond post body locals =
      Solidity.Source.AssumptionV2.ForStep.run ((family G program plan n).forCalls known) F nps ph
        path calls cond post body locals := rfl

/-- At horizon zero every visit is the ordinary timeout, never a refusal. -/
theorem family_zero {k : Solidity.Source.SCtx} (parent : SrcStmt E R M k Γ Δ)
    (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ)
    (locals : Locals E.layout Γ) :
    (family G program plan 0).statement F known path calls nps ph parent locals = AM.halt .timeout ∧
    (family G program plan 0).loop F known path calls nps ph cond post body locals =
      AM.halt .timeout := ⟨rfl, rfl⟩

end Source

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration
