import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch
import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopGuards

/-!
Exact one-iteration executions of `while`, `do`/`while` and `for` for the loop-lowering
simulation (`Solidity.Goals.lowerLoopsCorrect`, step w3l-loop-iteration-execution). No
decoder, state relation or policy is fixed.

Source (`while_run`, `do_run`, `for_iter_run`, `for_run`): the actual successors
`StatementStep.whileLoop`/`doWhile`/`forLoop` and `ForStep.run` are the condition read at the
actual locals and state (`readGuard`, events and logs retained), the body result, the real
scope restore (`resume`) and the recursive continuation. `family_while`/`family_do`/
`family_for`/`family_loop` charge one horizon per visit; `family_zero` is the timeout.

Intrinsic (`loop_unfold`, `lowered_unfold`, `lowered_do_unfold`): the lowered loop is the test
of its ordered exit flags, the condition (or the `do` first flag), one body with its local
drop, and the loop again (`again`). `again_exit` ties a set break or return flag to the loop's
end at the dropped post-body state; `declFlag_run` and `guardedUpdate_run` are the emitted
flag declarations (the per-iteration continue reset included) and the guarded `for` update.
`loop_halt_iff` places every halt, exhaustion and divergence alike.

Composition (`compose_head`, `compose_body`): an arbitrary result relation is carried through
one loop head and one body result. The body enters only as `bodySimulation`, which
w3l-sim-loops discharges with its child simulation.

Named hypotheses from w3l-loop-iteration-equations: none. Checkpoint 9d63711d20bf was not
reachable from this lane; every equation used here is proved below from the definitions.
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

/-- A Source continuation from the locals and state a loop goes on at. -/
abbrev Again (E : Env) (Γ : RCtx) := Locals E.layout Γ → SrcState E → SrcResult E Γ Γ
private abbrev SOut (E : Env) (Γ Δ : RCtx) := Solidity.Source.Out E.layout Γ Δ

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

/-- A pre-tested loop head: a failed read halts, `false` leaves the loop normally at the
post-condition locals, `true` enters the body. -/
def headOutcome (g : GuardOutcome E Γ) (enter : Again E Γ) : SrcResult E Γ Γ :=
  match g with
  | .failed why after => (.error why, after)
  | .decided false next after => (.ok (.normal next), after)
  | .decided true next after => enter next after

/-- The loop's reading of one body result: a normal exit restores the loop scope (or halts
`stuck "scope"`) and goes on, `continue` goes on at its own locals, `break` ends normally,
`return` and failures pass. -/
def resume (again : Again E Γ) : SrcResult E Γ Δ → SrcResult E Γ Γ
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
private theorem resume_bind (action : AM E [] (SOut E Γ Δ)) (next : SOut E Γ Δ → AM E [] (SOut E Γ Γ))
    (go : Locals E.layout Γ → AM E [] (SOut E Γ Γ)) (again : Again E Γ) (before : SrcState E)
    (tail : ∀ l s, (go l).run s = again l s)
    (normal : ∀ l, next (.normal l) = AM.lift (Solidity.Source.EM.lift (l.restore Γ)) >>= go)
    (cont : ∀ l, next (.cont l) = go l) (brk : ∀ l, next (.brk l) = pure (.normal l))
    (ret : ∀ l, next (.ret l) = pure (.ret l)) :
    (action >>= next).run before = resume again (action.run before) := by
  rw [AM.run_bind]
  rcases action.run before with ⟨why | out, after⟩
  · rfl
  · cases out with
    | normal l =>
      show (next (.normal l)).run after = _
      rw [normal, AM.run_bind, AM.lift_run]
      simp only [resume]
      cases l.restore Γ with
      | error why => rfl
      | ok restored => exact tail restored after
    | cont l => show (next (.cont l)).run after = _; rw [cont]; exact tail l after
    | brk l => show (next (.brk l)).run after = _; rw [brk]; rfl
    | ret l => show (next (.ret l)).run after = _; rw [ret]; rfl

variable (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
  (path : List Nat) (calls : List Decl) (locals : Locals E.layout Γ) (before : SrcState E)

/-- Complete result equation of one `while` visit. -/
theorem while_run {lp : Bool} (cond : RExpr E Γ .bool) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) :
    (whileLoop ops F nps ph path calls (lp := lp) cond body locals).run before =
      headOutcome (readGuard (ops.expression F (path ++ [0]) calls cond) locals before)
        fun next after => resume
          (fun l s => (ops.statement F path calls nps ph (.whileLoop (l := lp) cond body) l).run s)
          ((ops.statement F (path ++ [1]) calls nps ph body next).run after) := by
  unfold whileLoop readGuard headOutcome
  read_guard
  · rfl
  · exact resume_bind _ _ _ _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)

/-- The `do`/`while` condition step after a resumed body. -/
private def doTail {lp : Bool} (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (l : Locals E.layout Γ) : AM E [] (SOut E Γ Γ) := do
  let (cv, l3) ← AM.sub l (ops.expression F (path ++ [1]) calls cond)
  match ← AM.lift (Solidity.Source.getV cv) with
  | .bool true => ops.statement F path calls nps ph (.doWhile (l := lp) body cond) l3
  | _ => pure (.normal l3)

/-- Complete result equation of one `do`/`while` visit: the body first, then the condition
at the resumed locals and the post-body state. -/
theorem do_run {lp : Bool} (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool) :
    (doWhile ops F nps ph path calls (lp := lp) body cond locals).run before =
      resume (fun l s => headOutcome (readGuard (ops.expression F (path ++ [1]) calls cond) l s)
          fun next after =>
            (ops.statement F path calls nps ph (.doWhile (l := lp) body cond) next).run after)
        ((ops.statement F (path ++ [0]) calls nps ph body locals).run before) := by
  refine resume_bind (ops.statement F (path ++ [0]) calls nps ph body locals) _
    (doTail ops F nps ph path calls (lp := lp) body cond) _ before ?_ ?_ ?_ ?_ ?_
  · intro l s
    unfold doTail readGuard headOutcome
    read_guard <;> rfl
  all_goals intro _; rfl

/-- The `for` condition: an absent one is `true` at the unchanged locals and state. -/
def forGuard (ops : ForCalls E) (F : Fr) (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ)
    (locals : Locals E.layout Γ) (before : SrcState E) : GuardOutcome E Γ :=
  match cond with
  | .none => .decided true locals before
  | .some e => readGuard (ops.expression F (path ++ [0]) calls e) locals before

/-- The `for` update before the next visit: its value is discarded, its locals and state
are kept, its failure halts. -/
def forPost (ops : ForCalls E) (F : Fr) (path : List Nat) (calls : List Decl) (post : ROptExpr E Γ)
    (again : Again E Γ) : Again E Γ := fun l s =>
  match post with
  | .none => again l s
  | .some e =>
    match (AM.sub l (ops.expression F (path ++ [2]) calls e)).run s with
    | (.error why, after) => (.error why, after)
    | (.ok (_, l3), after) => again l3 after

/-- The `for` update step and the next visit, after a resumed body. -/
private def forGo (ops : ForCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (l2 : Locals E.layout Γ) : AM E [] (SOut E Γ Γ) := do
  let l3 ← match post with
    | .none => pure l2
    | .some e => do pure (← AM.sub l2 (ops.expression F (path ++ [2]) calls e)).2
  ops.loop F path calls nps ph cond post body l3

/-- Complete result equation of one `for` visit (`ForStep.run`), for every condition and
update shape. -/
theorem for_iter_run (ops : ForCalls E) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) :
    (Solidity.Source.AssumptionV2.ForStep.run ops F nps ph path calls cond post body locals).run
        before =
      headOutcome (forGuard ops F path calls cond locals before) fun next after =>
        resume (forPost ops F path calls post fun l s =>
            (ops.loop F path calls nps ph cond post body l).run s)
          ((ops.statement F (path ++ [1]) calls nps ph body next).run after) := by
  have tail : ∀ (l : Locals E.layout Γ) (s : SrcState E),
      (forGo ops F nps ph path calls cond post body l).run s = forPost ops F path calls post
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
  unfold Solidity.Source.AssumptionV2.ForStep.run forGuard
  cases cond with
  | none =>
    refine resume_bind (ops.statement F (path ++ [1]) calls nps ph body locals) _ _ _ before tail
      ?_ ?_ ?_ ?_
    all_goals intro _; rfl
  | some e =>
    show (AM.sub locals (ops.expression F (path ++ [0]) calls e) >>= _).run before =
      headOutcome (readGuard (ops.expression F (path ++ [0]) calls e) locals before) _
    unfold readGuard headOutcome
    read_guard
    · rfl
    · refine resume_bind (ops.statement F (path ++ [1]) calls nps ph body _) _ _ _ _ tail
        ?_ ?_ ?_ ?_
      all_goals intro _; rfl

/-- The `for` statement's exit: the loop's `normal` and `return` leave the initializer
scope; `break`/`continue` cannot escape the loop. -/
def forExit : SrcResult E Δ Δ → SrcResult E Γ Γ
  | (.error why, after) => (.error why, after)
  | (.ok (.normal l), after) => (match l.restore Γ with
    | .ok r => .ok (.normal r) | .error why => .error (.source why), after)
  | (.ok (.ret l), after) => (match l.restore Γ with
    | .ok r => .ok (.ret r) | .error why => .error (.source why), after)
  | (.ok _, after) => (.error (.source (.stuck "for loop")), after)

/-- Complete result equation of the `for` statement, for every initializer: only its normal
completion enters the loop, at its own locals and state. -/
theorem for_run (init : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : ROptBool E Δ) (post : ROptExpr E Δ)
    (body : SrcStmt E R M ⟨true, u⟩ Δ Θ) :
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
  (plan : Solidity.Source.FailureExecution.RuntimePlan) (n : Nat) (known : Bool) {l : Bool}
  (parent : SrcStmt E R M ⟨l, u⟩ Γ Γ)

theorem family_while (cond : RExpr E Γ .bool) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ)
    (shape : StatementWhile parent cond body) :
    (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      whileLoop ((family G program plan n).statementCalls known) F nps ph path calls (lp := l)
        cond body locals := by
  cases shape <;> rfl

theorem family_do (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (shape : statementHead parent = .doWhile body cond) :
    (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      doWhile ((family G program plan n).statementCalls known) F nps ph path calls (lp := l)
        body cond locals := by
  show Solidity.Source.AssumptionV2.StatementStep.run G F n nps ph plan known _ path calls parent
    locals = _
  rw [← Solidity.Source.AssumptionV2.Traversal.statementHead_run G F n nps ph plan known _ path
    calls parent locals, shape]
  rfl

theorem family_for (init : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : ROptBool E Δ) (post : ROptExpr E Δ)
    (body : SrcStmt E R M ⟨true, u⟩ Δ Θ) (shape : StatementFor parent init cond post body) :
    (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      forLoop ((family G program plan n).statementCalls known) F nps ph path calls init cond post
        body locals := by
  cases shape <;> rfl

/-- A `for` visit at horizon `n + 1` reads condition, body and update at `n`. -/
theorem family_loop (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) :
    (family G program plan (n + 1)).loop F known path calls nps ph cond post body locals =
      Solidity.Source.AssumptionV2.ForStep.run ((family G program plan n).forCalls known) F nps ph
        path calls cond post body locals := rfl

/-- At horizon zero every visit is the ordinary timeout, never a refusal. -/
theorem family_zero (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) :
    (family G program plan 0).statement F known path calls nps ph parent locals = AM.halt .timeout ∧
    (family G program plan 0).loop F known path calls nps ph cond post body locals =
      AM.halt .timeout := ⟨rfl, rfl⟩

end Source

/-! ## Intrinsic -/

section Intrinsic

open Solidity.Correctness.Lowering.Loops (notB)

variable {C : Contract} {Γ Γ₁ : Ctx}

/-- After one body result: its halt, or the iteration's locals dropped and the
loop again from there, the heap growth carried. -/
def again (c : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) {H : HTy} :
    TRes (Solidity.Out C H Γ₁) → TRes (Solidity.Out C H Γ)
  | .error e => .error e
  | .ok o => (TRun.loop c h body (o.st.drop h)).map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩

/-- A lowered loop head: an active exit flag or a `false` read stays, a failed
read halts, `true` enters. -/
def intHead {α : Type} (exited : Bool) (read : TRes Bool) (stay enter : TRes α) : TRes α :=
  if exited then stay else
    match read with
    | .error e => .error e
    | .ok false => stay
    | .ok true => enter

/-- One iteration of the intrinsic loop (`TRun.loop`, which is `Stmt.run` of
`.loop` by `Stmt.run_loop`). -/
theorem loop_unfold (c : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) (σ : State C Γ) :
    TRun.loop c h body σ =
      intHead false (c.evalT σ) (.ok ⟨σ, List.prefix_refl _⟩) (again c h body (body σ)) := by
  unfold TRun.loop
  rw [TLoop.run_unfold]
  simp only [TLoop.step, intHead, Bool.false_eq_true, if_false]
  cases c.evalT σ with
  | error e => rfl
  | ok b =>
    cases b with
    | false => rfl
    | true =>
      cases body σ with
      | error e => rfl
      | ok o =>
        exact TLoop.run_map
          (fun o' : Solidity.Out C o.st.H Γ => (⟨o'.st, o.ext.trans o'.ext⟩ : Solidity.Out C σ.H Γ))
          (fun _ => rfl) (fun a => by cases body a.st <;> rfl) ⟨o.st.drop h, List.prefix_refl _⟩

/-- The emitted loop: its ordered break and return flags are tested before the
condition, which is read only when none is set. -/
theorem lowered_unfold (flags : List (Idx Γ (.val .bool))) (tail : Val C Γ .bool) (h : Ext Γ Γ₁)
    (body : TStep C Γ Γ₁) (σ : State C Γ) :
    TRun.loop (orderedExitGuard flags tail) h body σ =
      intHead (flags.any fun flag => TEnv.get flag σ.env) (tail.evalT σ)
        (.ok ⟨σ, List.prefix_refl _⟩) (again (orderedExitGuard flags tail) h body (body σ)) := by
  rw [loop_unfold, orderedExitGuardResult]
  unfold intHead
  cases flags.any fun flag => TEnv.get flag σ.env <;> rfl

/-- The emitted `do`/`while` loop: with no exit set, the first flag enters the
body without reading the condition. -/
theorem lowered_do_unfold (flags : List (Idx Γ (.val .bool))) (first : Idx Γ (.val .bool))
    (cond : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) (σ : State C Γ) :
    TRun.loop (orderedExitGuard flags (.binop .or rfl rfl (.simple (.local first)) cond)) h body σ =
      intHead (flags.any fun flag => TEnv.get flag σ.env)
        (match (TEnv.get first σ.env : Bool) with
          | true => .ok true
          | false => cond.evalT σ)
        (.ok ⟨σ, List.prefix_refl _⟩)
        (again (orderedExitGuard flags (.binop .or rfl rfl (.simple (.local first)) cond)) h body
          (body σ)) := by
  rw [lowered_unfold]
  exact congrArg (fun read => intHead _ read _ _) (doFirstGuardResult [] first cond σ)

/-- A break or return flag set by the body ends the loop at the dropped
post-body state: neither condition nor body runs again. -/
theorem again_exit (flags : List (Idx Γ (.val .bool))) (tail : Val C Γ .bool) (h : Ext Γ Γ₁)
    (body : TStep C Γ Γ₁) {H : HTy} (o : Solidity.Out C H Γ₁)
    (exited : (flags.any fun flag => TEnv.get flag (o.st.drop h).env) = true) :
    again (orderedExitGuard flags tail) h body (.ok o) = .ok ⟨o.st.drop h, o.ext⟩ := by
  show (TRun.loop _ h body (o.st.drop h)).map _ = _
  rw [lowered_unfold]
  simp only [intHead, exited, if_true]
  rfl

/-- Every halt of the loop, exhaustion and divergence alike, is the
condition's, the first body's, or the halt of the loop after that body. -/
theorem loop_halt_iff (c : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) (σ : State C Γ)
    (e : THalt) :
    TRun.loop c h body σ = .error e ↔
      c.evalT σ = .error e ∨ c.evalT σ = .ok true ∧ (body σ = .error e ∨
        ∃ o, body σ = .ok o ∧ TRun.loop c h body (o.st.drop h) = .error e) := by
  rw [loop_unfold]
  cases c.evalT σ with
  | error e' => simp [intHead]
  | ok b =>
    cases b with
    | false => simp [intHead]
    | true =>
      cases body σ with
      | error e' => simp [intHead, again]
      | ok o => cases hl : TRun.loop c h body (o.st.drop h) <;> simp [intHead, again, hl, Except.map]

/-- A one-statement program runs as its statement. -/
theorem single_run {Γ' : Ctx} (s : Stmt C Γ Γ') (σ : State C Γ) :
    (Prog.cons s .nil).run σ = s.run σ := by
  cases hs : s.run σ with
  | error e => show TRun.seq s.runR _ σ = _; simp only [TRun.seq, Stmt.run] at hs ⊢; rw [hs]
  | ok o => rw [Prog.run_cons_ok hs]; rfl

/-- An emitted flag declaration (`first = true`, `brk`/`ret`/`cnt = false`,
the continue flag once per iteration) pushes its literal and runs the rest. -/
theorem declFlag_run (name : Var) (v : Bool) (rest : Prog C (.val .bool :: Γ) Γ₁) (σ : State C Γ) :
    (Prog.cons (.declLocal .bool name (some (.simple (.bool v)))) rest).run σ =
      (rest.run (σ.push (t := .val .bool) v)).map
        fun out => ⟨out.st, (List.prefix_refl _).trans out.ext⟩ :=
  Prog.run_cons_ok (o := (⟨σ.push (t := .val .bool) v, List.prefix_refl _⟩ : Solidity.Out C σ.H _)) rfl

/-- The emitted `for` update at the end of an iteration with exits: skipped
when a break or return flag is set, else run and its locals dropped. -/
theorem guardedUpdate_run (earlier : List (Idx Γ (.val .bool))) (last : Idx Γ (.val .bool))
    (update : Prog C Γ Γ₁) (σ : State C Γ) :
    (Prog.cons (.ite (orderedExitGuard earlier (notB (.simple (.local last)))) update .nil)
        .nil).run σ =
      if (earlier ++ [last]).any (fun flag => TEnv.get flag σ.env) then
        .ok ⟨σ, List.prefix_refl _⟩
      else (update.run σ).map (fun out => ⟨out.st.drop update.ext, out.ext⟩) := by
  rw [single_run, bareForGuardedUpdateResult]

end Intrinsic

/-! ## Composition -/

section Compose

variable {E : Env} {Γ Δ : RCtx} {α β : Type}

/-- A head whose exit flag is set stays (`lowered_unfold` supplies the flag
test; the flag-clear case is `compose_head`). -/
theorem intHead_exited (read : TRes Bool) (stay enter : TRes α) :
    intHead true read stay enter = stay := rfl

/-- One loop head on both sides with no exit flag set, for an arbitrary result
relation, total in the pairings of Source and intrinsic condition outcomes. -/
theorem compose_head (Rel : SrcResult E Γ Γ → TRes α → Prop) (g : GuardOutcome E Γ)
    (enterS : Locals E.layout Γ → SrcState E → SrcResult E Γ Γ) (read : TRes Bool)
    (stay enter : TRes α)
    (hfail : ∀ why after e, g = .failed why after → read = .error e →
      Rel (.error why, after) (.error e))
    (hfailDecided : ∀ why after v, g = .failed why after → read = .ok v →
      Rel (.error why, after) (if v then enter else stay))
    (hdecidedFail : ∀ b next after e, g = .decided b next after → read = .error e →
      Rel (headOutcome g enterS) (.error e))
    (hcross : ∀ b next after v, g = .decided b next after → read = .ok v → b ≠ v →
      Rel (headOutcome g enterS) (if v then enter else stay))
    (hstay : ∀ next after, g = .decided false next after → read = .ok false →
      Rel (.ok (.normal next), after) stay)
    (henter : ∀ next after, g = .decided true next after → read = .ok true →
      Rel (enterS next after) enter) :
    Rel (headOutcome g enterS) (intHead false read stay enter) := by
  cases hg : g with
  | failed why after =>
    cases hr : read with
    | error e => exact hfail why after e hg hr
    | ok v => cases v <;> exact hfailDecided why after _ hg hr
  | decided b next after =>
    cases hr : read with
    | error e => exact hg ▸ hdecidedFail b next after e hg hr
    | ok v =>
      cases b <;> cases v
      · exact hstay next after hg hr
      · exact hg ▸ hcross false next after true hg hr (by decide)
      · exact hg ▸ hcross true next after false hg hr (by decide)
      · exact henter next after hg hr

/-- One body result on both sides. `bodySimulation` is the only way the body
enters; each Source outcome is carried through the real restore to the loop's
reading of it (`resume`), against the intrinsic continuation `againI` (`again`,
whose flag exits are `again_exit`). -/
theorem compose_body (Rel : SrcResult E Γ Γ → TRes β → Prop)
    (BodyRel : SrcResult E Γ Δ → TRes α → Prop)
    (againS : Locals E.layout Γ → SrcState E → SrcResult E Γ Γ) (againI : TRes α → TRes β)
    (src : SrcResult E Γ Δ) (int : TRes α) (bodySimulation : BodyRel src int)
    (failed : ∀ why after, BodyRel (.error why, after) int → Rel (.error why, after) (againI int))
    (normal : ∀ l restored after, l.restore Γ = .ok restored →
      BodyRel (.ok (.normal l), after) int → Rel (againS restored after) (againI int))
    (scope : ∀ l why after, l.restore Γ = .error why →
      BodyRel (.ok (.normal l), after) int → Rel (.error (.source why), after) (againI int))
    (continued : ∀ l after, BodyRel (.ok (.cont l), after) int →
      Rel (againS l after) (againI int))
    (broke : ∀ l after, BodyRel (.ok (.brk l), after) int →
      Rel (.ok (.normal l), after) (againI int))
    (returned : ∀ l after, BodyRel (.ok (.ret l), after) int →
      Rel (.ok (.ret l), after) (againI int)) :
    Rel (resume againS src) (againI int) := by
  rcases src with ⟨why | out, after⟩
  · exact failed why after bodySimulation
  · cases out with
    | normal l =>
      simp only [resume]
      cases hr : l.restore Γ with
      | error why => exact scope l why after hr bodySimulation
      | ok restored => exact normal l restored after hr bodySimulation
    | cont l => exact continued l after bodySimulation
    | brk l => exact broke l after bodySimulation
    | ret l => exact returned l after bodySimulation

end Compose

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration
