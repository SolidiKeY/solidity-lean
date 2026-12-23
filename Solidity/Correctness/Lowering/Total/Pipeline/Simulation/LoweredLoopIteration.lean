import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch
import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopGuards
import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoopIteration

/-!
Exact one-iteration executions of `while`, `do`/`while` and `for` for the loop-lowering simulation
(`Solidity.Goals.lowerLoopsCorrect`, step w3l-loop-iteration-execution); no decoder, state relation or
policy is fixed. Each one-iteration equation is the landed one of `LoopIteration`
(w3l-loop-iteration-equations), regrouped; none is taken as a hypothesis. Source (`while_run`, `do_run`, `for_iter_run`, `for_run`,
from `whileIterationResult`, `doWhileIterationResult`, `forIterationResult`, `forInitializerResult`):
the condition read at the actual locals and state (`readGuard`), the body result, the real scope
restore (`resume`) and the recursive continuation; `family_*` (the `*AtFuel` equations) charge one
horizon per visit. Intrinsic (`loop_unfold`, from `intrinsicLoopIterationResult`; `lowered_unfold`,
`lowered_do_unfold`): the lowered loop is the test of its ordered exit flags, the condition (or the
`do` first flag), one body with its local drop and the loop again (`again`). `again_exit`,
`declFlag_run` and `guardedUpdate_run` are the emitted flags and update. `compose_body` is the case
split of a result relation on one Source body result (`againI` stays abstract); the body enters only
as `bodySimulation`. `while_at`, `do_at` and `for_at` are the Source equations at horizon `n + 1`.
`loop_diverges` gives divergence from an invariant; `loop_fuel` gives an iteration count for any other
result (one direction only). `for_iteration` is a body followed by the exit-guarded update (exits
present; the body is one abstract step), `for_iteration_bare` the unguarded one; `for_block` is a
block of an initializer and a loop. `while_timeout` is the Source twin of `loop_diverges`: an invariant
gives the timeout at every horizon; `loop_of_fuel` is the converse of `loop_fuel`. `cnt_iteration` is the
run-time continue flag across an iteration; `counter_compose` chains the lowerer's fresh-name counter
across a loop and what follows it (from `LoopCounter`). `do_timeout` and `for_timeout` are
`while_timeout` for `do` and `for` (over `GoesOn`, `HeadOn`, `PostOn`, `resume_timeout`, `head_timeout`);
`compose_head` pairs one Source and one intrinsic loop head under `ControlBranch.GuardAgree`.
`for_spliced`, `for_spliced_cnt` and `for_spliced_bare` run the spliced emitted `for` iteration
(`loopFinish`: the continue flag, the body program joined with the update, guarded or not). `counter_order` is the
lowerer's counter inside one loop (the body first, then the emitted flags, guards and heads; from
`LoopCounter.loopFinish_counter_split`). Pending: the pairing of the two non-termination invariants,
which needs the simulation relation.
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
/-- A condition read, then the Boolean read (`ControlBranch.guard` is the instance at `path ++ [0]`). -/
def readGuard (action : AM E Γ (Solidity.Source.RVal E.layout .bool)) (locals : Locals E.layout Γ)
    (before : SrcState E) : GuardOutcome E Γ :=
  match (AM.sub locals action).run before with
  | (.error why, after) => .failed why after
  | (.ok (value, next), middle) =>
    match value.get with
    | .ok (.bool b) => .decided b next middle
    | .error why => .failed (.source why) middle
/-- A pre-tested head: a failed read halts, `false` leaves normally at its locals, `true` enters. -/
def headOutcome (g : GuardOutcome E Γ) (enter : Again E Γ) : SrcResult E Γ Γ :=
  match g with
  | .failed why after => (.error why, after)
  | .decided false next after => (.ok (.normal next), after)
  | .decided true next after => enter next after
/-- The loop's reading of one body result: a normal exit restores the loop scope (or halts `stuck
"scope"`) and goes on, `continue` goes on, `break` ends normally, `return` and failures pass. -/
def resume (again : Again E Γ) : SrcResult E Γ Δ → SrcResult E Γ Γ
  | (.error why, after) => (.error why, after)
  | (.ok (.normal l), after) =>
    match l.restore Γ with
    | .ok restored => again restored after
    | .error why => (.error (.source why), after)
  | (.ok (.cont l), after) => again l after
  | (.ok (.brk l), after) => (.ok (.normal l), after)
  | (.ok (.ret l), after) => (.ok (.ret l), after)
private theorem lift_ok {α : Type} (v : α) (s : SrcState E) :
    (AM.lift (Solidity.Source.EM.lift (.ok v))).run s = (.ok v, s) := rfl
private theorem pure_run {α : Type} (v : α) (s : SrcState E) : (pure v : AM E [] α).run s = (.ok v, s) := rfl
/-- Splits a condition read, leaving the `false` and the `true` goal. -/
local macro "read_guard" : tactic => `(tactic|
  (generalize (AM.sub _ _).run _ = r; rcases r with ⟨why | ⟨value, next⟩, middle⟩; rfl
   simp only [Solidity.Source.getV]
   rcases hget : value.get with why | v; rfl
   obtain ⟨b, hb⟩ := bool_val v; subst hb; cases b <;> simp only [lift_ok, pure_run]))
/-- Splits a body result against `resume`; `c` closes the continuation goals. -/
local macro "resume_cases" t:term " by " c:tacticSeq : tactic => `(tactic|
  (generalize $t = r; rcases r with ⟨why | out, after⟩; rfl
   cases out <;> try rfl
   case normal inner =>
     simp only [resume]; cases Locals.restore inner _ <;> first | rfl | (simp only [lift_ok]; ($c))
   all_goals ($c)))

variable (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
  (path : List Nat) (calls : List Decl) (locals : Locals E.layout Γ) (before : SrcState E)
/-- Complete result equation of one `while` visit (`whileIterationResult`, regrouped). -/
theorem while_run {lp : Bool} (cond : RExpr E Γ .bool) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) :
    (whileLoop ops F nps ph path calls (lp := lp) cond body locals).run before =
      headOutcome (readGuard (ops.expression F (path ++ [0]) calls cond) locals before) fun next after =>
        resume (fun l s => (ops.statement F path calls nps ph (.whileLoop (l := lp) cond body) l).run s)
          ((ops.statement F (path ++ [1]) calls nps ph body next).run after) := by
  rw [Solidity.Source.AssumptionV2.whileIterationResult]
  unfold readGuard headOutcome
  read_guard
  resume_cases (ops.statement F (path ++ [1]) calls nps ph body _).run _ by rfl
/-- One `do`/`while` visit: the body, then the condition at the resumed locals and post-body state. -/
theorem do_run {lp : Bool} (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool) :
    (doWhile ops F nps ph path calls (lp := lp) body cond locals).run before =
      resume (fun l s => headOutcome (readGuard (ops.expression F (path ++ [1]) calls cond) l s)
          fun next after => (ops.statement F path calls nps ph (.doWhile (l := lp) body cond) next).run after)
        ((ops.statement F (path ++ [0]) calls nps ph body locals).run before) := by
  refine (Solidity.Source.AssumptionV2.doWhileIterationResult ops F nps ph path calls body cond locals
    before).trans ?_
  generalize (ops.statement F (path ++ [0]) calls nps ph body locals).run before = r
  rcases r with ⟨why | out, after⟩
  · rfl
  cases out <;> try rfl
  case normal inner =>
    simp only [resume]
    cases Locals.restore inner _
    · rfl
    · simp only [lift_ok]; unfold readGuard headOutcome; read_guard
  case cont l => dsimp only [resume]; unfold readGuard headOutcome; read_guard
/-- The `for` condition: an absent one is `true` at the unchanged locals and state. -/
def forGuard (ops : ForCalls E) (F : Fr) (path : List Nat) (calls : List Decl) (cond : ROptBool E Γ)
    (locals : Locals E.layout Γ) (before : SrcState E) : GuardOutcome E Γ :=
  match cond with
  | .none => .decided true locals before
  | .some e => readGuard (ops.expression F (path ++ [0]) calls e) locals before
/-- The `for` update before the next visit: value discarded, locals and state kept, failure halts. -/
def forPost (ops : ForCalls E) (F : Fr) (path : List Nat) (calls : List Decl) (post : ROptExpr E Γ)
    (again : Again E Γ) : Again E Γ := fun l s =>
  match post with
  | .none => again l s
  | .some e =>
    match (AM.sub l (ops.expression F (path ++ [2]) calls e)).run s with
    | (.error why, after) => (.error why, after)
    | (.ok (_, l3), after) => again l3 after
local macro "for_tail" t:term : tactic => `(tactic|
  resume_cases $t by
    try simp only [resume]
    unfold forPost
    cases ‹ROptExpr _ _› with
    | none => rfl
    | some e => dsimp only; generalize (AM.sub _ _).run _ = q; rcases q with ⟨_ | ⟨_, _⟩, _⟩ <;> rfl)
/-- Complete result equation of one `for` visit (`ForStep.run`), for every condition and update. -/
theorem for_iter_run (ops : ForCalls E) (cond : ROptBool E Γ) (post : ROptExpr E Γ)
    (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) :
    (Solidity.Source.AssumptionV2.ForStep.run ops F nps ph path calls cond post body locals).run before =
      headOutcome (forGuard ops F path calls cond locals before) fun next after =>
        resume (forPost ops F path calls post fun l s => (ops.loop F path calls nps ph cond post body l).run s)
          ((ops.statement F (path ++ [1]) calls nps ph body next).run after) := by
  refine (Solidity.Source.AssumptionV2.forIterationResult ops F nps ph path calls cond post body locals
    before).trans ?_
  cases cond with
  | none => simp only [forGuard, headOutcome, pure_run]; for_tail (ops.statement F (path ++ [1]) calls nps ph body _).run _
  | some e =>
    simp only [forGuard, AM.run_bind]
    unfold readGuard headOutcome
    read_guard
    for_tail (ops.statement F (path ++ [1]) calls nps ph body _).run _
/-- The `for` exit: `normal` and `return` leave the initializer scope; `break`/`continue` are stuck. -/
def forExit : SrcResult E Δ Δ → SrcResult E Γ Γ
  | (.error why, after) => (.error why, after)
  | (.ok (.normal l), after) =>
    (match l.restore Γ with | .ok r => .ok (.normal r) | .error why => .error (.source why), after)
  | (.ok (.ret l), after) =>
    (match l.restore Γ with | .ok r => .ok (.ret r) | .error why => .error (.source why), after)
  | (.ok _, after) => (.error (.source (.stuck "for loop")), after)
/-- The `for` statement, for every initializer: only its normal completion enters the loop. -/
theorem for_run (init : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : ROptBool E Δ) (post : ROptExpr E Δ)
    (body : SrcStmt E R M ⟨true, u⟩ Δ Θ) :
    (forLoop ops F nps ph path calls init cond post body locals).run before =
      match (ops.statement F (path ++ [0]) calls nps ph init locals).run before with
      | (.error why, after) => (.error why, after)
      | (.ok (.normal l1), after) => forExit ((ops.loop F (path ++ [1]) calls nps ph cond post body l1).run after)
      | (.ok _, after) => (.error (.source (.stuck "for initializer")), after) := by
  refine (Solidity.Source.AssumptionV2.forInitializerResult ops F nps ph path calls init cond post body
    locals before).trans ?_
  generalize (ops.statement F (path ++ [0]) calls nps ph init locals).run before = r
  rcases r with ⟨why | out, after⟩
  · rfl
  cases out <;> try rfl
  dsimp only
  generalize (ops.loop F (path ++ [1]) calls nps ph cond post body _).run after = q
  rcases q with ⟨why | out, final⟩
  · rfl
  cases out <;> try rfl
  all_goals (simp only [forExit, AM.run_bind, AM.lift_run]; cases Locals.restore _ _ <;> rfl)
/-! ### Horizon: one unit per visit of the closed family -/

variable (G : Glob E) (program : Solidity.Source.AssumptionV2.Program G.prog)
  (plan : Solidity.Source.FailureExecution.RuntimePlan) (n : Nat) (known : Bool) {l : Bool}
  (parent : SrcStmt E R M ⟨l, u⟩ Γ Γ)

theorem family_while (cond : RExpr E Γ .bool) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ)
    (shape : StatementWhile parent cond body) :
    (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      whileLoop ((family G program plan n).statementCalls known) F nps ph path calls (lp := l) cond body
        locals := by
  cases shape
  · exact Solidity.Source.AssumptionV2.whileIterationAtFuel G program plan n F known nps ph path calls _ _ locals
  · rfl

theorem family_do (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (shape : statementHead parent = .doWhile body cond) :
    (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      doWhile ((family G program plan n).statementCalls known) F nps ph path calls (lp := l) body cond
        locals := by
  show Solidity.Source.AssumptionV2.StatementStep.run G F n nps ph plan known _ path calls parent locals = _
  rw [← Solidity.Source.AssumptionV2.Traversal.statementHead_run G F n nps ph plan known _ path calls
    parent locals, shape]
  rfl

theorem family_for (init : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : ROptBool E Δ) (post : ROptExpr E Δ)
    (body : SrcStmt E R M ⟨true, u⟩ Δ Θ) (shape : StatementFor parent init cond post body) :
    (family G program plan (n + 1)).statement F known path calls nps ph parent locals =
      forLoop ((family G program plan n).statementCalls known) F nps ph path calls init cond post body
        locals := by
  cases shape
  · exact Solidity.Source.AssumptionV2.forInitializerAtFuel G program plan n F known nps ph path calls _ _ _ _ locals
  · rfl
/-- A `for` visit at horizon `n + 1` reads condition, body and update at `n`. -/
theorem family_loop (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) :
    (family G program plan (n + 1)).loop F known path calls nps ph cond post body locals =
      Solidity.Source.AssumptionV2.ForStep.run ((family G program plan n).forCalls known) F nps ph path
        calls cond post body locals :=
  Solidity.Source.AssumptionV2.forIterationAtFuel G program plan n F known nps ph path calls cond post body locals

/-- `while_run` at horizon `n + 1`: condition, body and the next visit all run at horizon `n`. -/
theorem while_at {lp : Bool} (cond : RExpr E Γ .bool) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) :
    ((family G program plan (n + 1)).statement F known path calls nps ph (.whileLoop (l := lp) cond body)
        locals).run before =
      headOutcome (readGuard (((family G program plan n).statementCalls known).expression F (path ++ [0])
          calls cond) locals before) fun next after =>
        resume (fun l s => ((family G program plan n).statement F known path calls nps ph
            (.whileLoop (l := lp) cond body) l).run s)
          (((family G program plan n).statement F known (path ++ [1]) calls nps ph body next).run after) :=
  (congrArg (·.run before) (Solidity.Source.AssumptionV2.whileIterationAtFuel G program plan n F known nps
    ph path calls cond body locals)).trans (while_run _ F nps ph path calls locals before cond body)
/-- `do_run` at horizon `n + 1`. -/
theorem do_at {lp : Bool} (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool) :
    ((family G program plan (n + 1)).statement F known path calls nps ph (.doWhile (l := lp) body cond)
        locals).run before =
      resume (fun l s => headOutcome (readGuard (((family G program plan n).statementCalls known).expression
            F (path ++ [1]) calls cond) l s) fun next after =>
          ((family G program plan n).statement F known path calls nps ph (.doWhile (l := lp) body cond)
            next).run after)
        (((family G program plan n).statement F known (path ++ [0]) calls nps ph body locals).run before) :=
  (congrArg (·.run before) (Solidity.Source.AssumptionV2.doWhileIterationAtFuel G program plan n F known nps
    ph path calls body cond locals)).trans (do_run _ F nps ph path calls locals before body cond)
/-- `for_iter_run` at horizon `n + 1`. -/
theorem for_at (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) :
    ((family G program plan (n + 1)).loop F known path calls nps ph cond post body locals).run before =
      headOutcome (forGuard ((family G program plan n).forCalls known) F path calls cond locals before)
        fun next after => resume (forPost ((family G program plan n).forCalls known) F path calls post
            fun l s => ((family G program plan n).loop F known path calls nps ph cond post body l).run s)
          (((family G program plan n).statement F known (path ++ [1]) calls nps ph body next).run after) :=
  (congrArg (·.run before) (family_loop F nps ph path calls locals G program plan n known cond post
    body)).trans (for_iter_run F nps ph path calls locals before _ cond post body)

/-- Source non-termination from an invariant: if at every horizon the condition read is the timeout or
`true`, and the body is then the timeout or goes on (normal with its scope restored, or `continue`)
inside the invariant, the `while` visit is the timeout at every horizon. -/
theorem while_timeout {lp : Bool} (cond : RExpr E Γ .bool) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ)
    (P : Locals E.layout Γ → SrcState E → Prop)
    (step : ∀ m l s, P l s →
      match readGuard (((family G program plan m).statementCalls known).expression F (path ++ [0]) calls cond)
        l s with
      | .failed why _ => why = .source .timeout
      | .decided false _ _ => False
      | .decided true next after =>
        match ((family G program plan m).statement F known (path ++ [1]) calls nps ph body next).run after with
        | (.error why, _) => why = .source .timeout
        | (.ok (.normal inner), final) => ∃ restored, inner.restore Γ = .ok restored ∧ P restored final
        | (.ok (.cont l'), final) => P l' final
        | (.ok _, _) => False) :
    ∀ m l s, P l s → (((family G program plan m).statement F known path calls nps ph
      (.whileLoop (l := lp) cond body) l).run s).1 = .error (.source .timeout)
  | 0, _, _, _ => rfl
  | m + 1, l, s, hp => by
    have h := step m l s hp
    rw [while_at]
    unfold headOutcome
    revert h
    generalize readGuard _ l s = g
    cases g with
    | failed why after => rintro rfl; rfl
    | decided b next after =>
      cases b
      · exact False.elim
      · dsimp only
        rcases ((family G program plan m).statement F known (path ++ [1]) calls nps ph body next).run after
          with ⟨why | out, final⟩
        · rintro rfl; rfl
        · cases out with
          | normal inner =>
            rintro ⟨restored, hr, hq⟩
            simp only [resume, hr]
            exact while_timeout cond body P step m restored final hq
          | cont l' => exact fun hq => while_timeout cond body P step m l' final hq
          | brk _ => exact False.elim
          | ret _ => exact False.elim

/-! ### Timeout invariants for `do` and `for` -/
/-- A body result that times out or goes on inside `P` (normal with its scope restored, or `continue`). -/
def GoesOn (P : Locals E.layout Γ → SrcState E → Prop) : SrcResult E Γ Δ → Prop
  | (.error why, _) => why = .source .timeout
  | (.ok (.normal inner), final) => ∃ restored, inner.restore Γ = .ok restored ∧ P restored final
  | (.ok (.cont l), final) => P l final
  | (.ok _, _) => False
/-- A condition read that times out or enters inside `P`. -/
def HeadOn (P : Locals E.layout Γ → SrcState E → Prop) : GuardOutcome E Γ → Prop
  | .failed why _ => why = .source .timeout
  | .decided false _ _ => False
  | .decided true next after => P next after
/-- The `for` update times out or goes on inside `P`. -/
def PostOn (ops : ForCalls E) (post : ROptExpr E Γ) (P : Locals E.layout Γ → SrcState E → Prop)
    (l : Locals E.layout Γ) (s : SrcState E) : Prop :=
  match post with
  | .none => P l s
  | .some e =>
    match (AM.sub l (ops.expression F (path ++ [2]) calls e)).run s with
    | (.error why, _) => why = .source .timeout
    | (.ok (_, l3), after) => P l3 after
theorem resume_timeout (P : Locals E.layout Γ → SrcState E → Prop) (again : Again E Γ)
    (hag : ∀ l s, P l s → (again l s).1 = .error (.source .timeout)) :
    ∀ r : SrcResult E Γ Δ, GoesOn P r → (resume again r).1 = .error (.source .timeout)
  | (.error _, _), h => congrArg Except.error h
  | (.ok (.normal _), _), ⟨_, hr, hp⟩ => by simp only [resume, hr]; exact hag _ _ hp
  | (.ok (.cont _), _), h => hag _ _ h
  | (.ok (.brk _), _), h => h.elim
  | (.ok (.ret _), _), h => h.elim
theorem head_timeout (P : Locals E.layout Γ → SrcState E → Prop) (enter : Again E Γ)
    (hen : ∀ l s, P l s → (enter l s).1 = .error (.source .timeout)) :
    ∀ g, HeadOn P g → (headOutcome g enter).1 = .error (.source .timeout)
  | .failed _ _, h => congrArg Except.error h
  | .decided false _ _, h => h.elim
  | .decided true _ _, h => hen _ _ h
/-- `while_timeout` for `do`/`while`: `P` holds at body entry; the body times out or goes on to a
condition read that times out or enters inside `P`. -/
theorem do_timeout {lp : Bool} (body : SrcStmt E R M ⟨true, u⟩ Γ Δ) (cond : RExpr E Γ .bool)
    (P : Locals E.layout Γ → SrcState E → Prop)
    (step : ∀ m l s, P l s → GoesOn (fun l' s' => HeadOn P (readGuard
      (((family G program plan m).statementCalls known).expression F (path ++ [1]) calls cond) l' s'))
      (((family G program plan m).statement F known (path ++ [0]) calls nps ph body l).run s)) :
    ∀ m l s, P l s → (((family G program plan m).statement F known path calls nps ph
      (.doWhile (l := lp) body cond) l).run s).1 = .error (.source .timeout)
  | 0, _, _, _ => rfl
  | m + 1, l, s, hp => by
    rw [do_at]
    exact resume_timeout _ _ (fun l' s' h => head_timeout P _
      (fun l'' s'' hq => do_timeout body cond P step m l'' s'' hq) _ h) _ (step m l s hp)
/-- `while_timeout` for a `for` visit: `P` holds at the visit; its condition times out or enters, the
body times out or goes on, and the update times out or returns inside `P`. -/
theorem for_timeout (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : SrcStmt E R M ⟨true, u⟩ Γ Δ)
    (P : Locals E.layout Γ → SrcState E → Prop)
    (step : ∀ m l s, P l s → HeadOn (fun next after => GoesOn
      (PostOn F path calls ((family G program plan m).forCalls known) post P)
      (((family G program plan m).statement F known (path ++ [1]) calls nps ph body next).run after))
      (forGuard ((family G program plan m).forCalls known) F path calls cond l s)) :
    ∀ m l s, P l s → (((family G program plan m).loop F known path calls nps ph cond post body l).run s).1 =
      .error (.source .timeout)
  | 0, _, _, _ => rfl
  | m + 1, l, s, hp => by
    rw [for_at]
    refine head_timeout _ _ (fun next after h => resume_timeout _ _ (fun l' s' hq => ?_) _ h) _ (step m l s hp)
    unfold forPost
    unfold PostOn at hq
    cases post with
    | none => exact for_timeout cond .none body P step m l' s' hq
    | some e =>
      dsimp only at hq ⊢
      revert hq
      rcases (AM.sub l' _).run s' with ⟨_ | ⟨_, l3⟩, after'⟩
      · exact congrArg Except.error
      · exact for_timeout cond (.some e) body P step m l3 after'
end Source

/-! ## Intrinsic -/
section Intrinsic
open Solidity.Correctness.Lowering.Loops (notB)

variable {C : Contract} {Γ Γ₁ : Ctx}
/-- After one body result: its halt, or its locals dropped and the loop again, heap growth carried. -/
def again (c : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) {H : HTy} :
    TRes (Solidity.Out C H Γ₁) → TRes (Solidity.Out C H Γ)
  | .error e => .error e
  | .ok o => (TRun.loop c h body (o.st.drop h)).map fun o' => ⟨o'.st, o.ext.trans o'.ext⟩
/-- A lowered head: a set exit flag or a `false` read stays, a failed read halts, `true` enters. -/
def intHead {α : Type} (exited : Bool) (read : TRes Bool) (stay enter : TRes α) : TRes α :=
  if exited then stay else match read with | .error e => .error e | .ok false => stay | .ok true => enter
/-- One iteration of the intrinsic loop (`TRun.loop` is `Stmt.run` of `.loop`, `Stmt.run_loop`). -/
theorem loop_unfold (c : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) (σ : State C Γ) :
    TRun.loop c h body σ =
      intHead false (c.evalT σ) (.ok ⟨σ, List.prefix_refl _⟩) (again c h body (body σ)) := by
  rw [intrinsicLoopIterationResult]
  simp only [intHead, Bool.false_eq_true, if_false]
  rcases c.evalT σ with e | (_ | _) <;> try rfl
  rcases body σ with e | o
  · rfl
  · exact TLoop.run_map
      (fun o' : Solidity.Out C o.st.H Γ => (⟨o'.st, o.ext.trans o'.ext⟩ : Solidity.Out C σ.H Γ))
      (fun _ => rfl) (fun a => by cases body a.st <;> rfl) ⟨o.st.drop h, List.prefix_refl _⟩
/-- The emitted loop: its ordered break/return flags come first; the condition is read if none is set. -/
theorem lowered_unfold (flags : List (Idx Γ (.val .bool))) (tail : Val C Γ .bool) (h : Ext Γ Γ₁)
    (body : TStep C Γ Γ₁) (σ : State C Γ) :
    TRun.loop (orderedExitGuard flags tail) h body σ =
      intHead (flags.any fun flag => TEnv.get flag σ.env) (tail.evalT σ)
        (.ok ⟨σ, List.prefix_refl _⟩) (again (orderedExitGuard flags tail) h body (body σ)) := by
  rw [loop_unfold, orderedExitGuardResult]
  unfold intHead
  cases flags.any fun flag => TEnv.get flag σ.env <;> rfl
/-- The emitted `do`/`while` loop: the first flag enters the body without reading the condition. -/
theorem lowered_do_unfold (flags : List (Idx Γ (.val .bool))) (first : Idx Γ (.val .bool))
    (cond : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) (σ : State C Γ) :
    TRun.loop (orderedExitGuard flags (.binop .or rfl rfl (.simple (.local first)) cond)) h body σ =
      intHead (flags.any fun flag => TEnv.get flag σ.env)
        (match (TEnv.get first σ.env : Bool) with | true => .ok true | false => cond.evalT σ)
        (.ok ⟨σ, List.prefix_refl _⟩)
        (again (orderedExitGuard flags (.binop .or rfl rfl (.simple (.local first)) cond)) h body (body σ)) := by
  rw [lowered_unfold]
  exact congrArg (fun read => intHead _ read _ _) (doFirstGuardResult [] first cond σ)
/-- A break or return flag set by the body ends the loop at the dropped post-body state. -/
theorem again_exit (flags : List (Idx Γ (.val .bool))) (tail : Val C Γ .bool) (h : Ext Γ Γ₁)
    (body : TStep C Γ Γ₁) {H : HTy} (o : Solidity.Out C H Γ₁)
    (exited : (flags.any fun flag => TEnv.get flag (o.st.drop h).env) = true) :
    again (orderedExitGuard flags tail) h body (.ok o) = .ok ⟨o.st.drop h, o.ext⟩ := by
  show (TRun.loop _ h body (o.st.drop h)).map _ = _
  rw [lowered_unfold]
  simp only [intHead, exited, if_true]
  rfl
/-- A one-statement program runs as its statement. -/
theorem single_run {Γ' : Ctx} (s : Stmt C Γ Γ') (σ : State C Γ) : (Prog.cons s .nil).run σ = s.run σ := by
  cases hs : s.run σ with
  | error e => show TRun.seq s.runR _ σ = _; simp only [TRun.seq, Stmt.run] at hs ⊢; rw [hs]
  | ok o => rw [Prog.run_cons_ok hs]; rfl
/-- An emitted flag declaration (`first = true`; `brk`/`ret`, and `cnt` once per iteration, `false`). -/
theorem declFlag_run (name : Var) (v : Bool) (rest : Prog C (.val .bool :: Γ) Γ₁) (σ : State C Γ) :
    (Prog.cons (.declLocal .bool name (some (.simple (.bool v)))) rest).run σ =
      (rest.run (σ.push (t := .val .bool) v)).map fun out => ⟨out.st, (List.prefix_refl _).trans out.ext⟩ :=
  Prog.run_cons_ok (o := (⟨σ.push (t := .val .bool) v, List.prefix_refl _⟩ : Solidity.Out C σ.H _)) rfl
/-- The emitted `for` update under exits: skipped when a flag is set, else run and its locals dropped. -/
theorem guardedUpdate_run (earlier : List (Idx Γ (.val .bool))) (last : Idx Γ (.val .bool))
    (update : Prog C Γ Γ₁) (σ : State C Γ) :
    (Prog.cons (.ite (orderedExitGuard earlier (notB (.simple (.local last)))) update .nil) .nil).run σ =
      if (earlier ++ [last]).any (fun flag => TEnv.get flag σ.env) then .ok ⟨σ, List.prefix_refl _⟩
      else (update.run σ).map (fun out => ⟨out.st.drop update.ext, out.ext⟩) := by
  rw [single_run, bareForGuardedUpdateResult]

/-! ### Divergence, fuel and the emitted `for` iteration -/
/-- Divergence: under an invariant that keeps the condition `true` and the body successful. -/
theorem loop_diverges (c : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) (P : State C Γ → Prop)
    (σ : State C Γ) (start : P σ)
    (step : ∀ τ, P τ → c.evalT τ = .ok true ∧ ∃ o, body τ = .ok o ∧ P (o.st.drop h)) :
    TRun.loop c h body σ = .error .diverge := by
  unfold TRun.loop
  refine TLoop.run_induct (P := fun o => P o.st) (Q := fun r => r = .error .diverge) start (fun τ hτ => ?_) rfl
  obtain ⟨hc, o, hb, hp⟩ := step τ.st hτ
  simp only [TLoop.step, hc, hb]
  exact hp
/-- Fuel: a result other than `diverge` (exhaustion included) is reached at some iteration count. -/
theorem loop_fuel (c : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) (σ : State C Γ)
    (halts : TRun.loop c h body σ ≠ .error .diverge) :
    ∃ n, TLoop.iterN (fun o : Solidity.Out C σ.H Γ => (body o.st).map fun o' => ⟨o'.st.drop h, o.ext.trans o'.ext⟩)
      (fun o => c.evalT o.st) n ⟨σ, List.prefix_refl _⟩ = .inr (TRun.loop c h body σ) := by
  unfold TRun.loop TLoop.run at halts ⊢
  split at halts
  · rename_i hex
    simp only [hex, dite_true]
    exact Classical.choose_spec hex
  · exact absurd rfl halts
/-- The converse of `loop_fuel`: a result reached at some iteration count is the loop's. -/
theorem loop_of_fuel (c : Val C Γ .bool) (h : Ext Γ Γ₁) (body : TStep C Γ Γ₁) (σ : State C Γ) (n : Nat)
    (r : TRes (Solidity.Out C σ.H Γ))
    (done : TLoop.iterN (fun o : Solidity.Out C σ.H Γ => (body o.st).map fun o' => ⟨o'.st.drop h, o.ext.trans o'.ext⟩)
      (fun o => c.evalT o.st) n ⟨σ, List.prefix_refl _⟩ = .inr r) : TRun.loop c h body σ = r :=
  TLoop.run_of_iterN done
/-- Two steps in sequence, the shape of a `for` iteration with no exit flag (body, then update). -/
theorem for_iteration_bare {Γ₂ : Ctx} (body : TStep C Γ Γ₁) (update : TStep C Γ₁ Γ₂) (σ : State C Γ) :
    TRun.seq body update σ =
      match body σ with
      | .error e => .error e
      | .ok o => (update o.st).map fun out => ⟨out.st, o.ext.trans out.ext⟩ := by
  unfold TRun.seq
  cases body σ <;> rfl
/-- The emitted `for` iteration: the body, then the update guarded by the exit flags, body locals live. -/
theorem for_iteration (earlier : List (Idx Γ₁ (.val .bool))) (last : Idx Γ₁ (.val .bool)) {Γ₂ : Ctx}
    (body : TStep C Γ Γ₁) (update : Prog C Γ₁ Γ₂) (σ : State C Γ) :
    TRun.seq body (Prog.cons (.ite (orderedExitGuard earlier (notB (.simple (.local last)))) update .nil)
        .nil).runR σ =
      match body σ with
      | .error e => .error e
      | .ok o => if (earlier ++ [last]).any (fun flag => TEnv.get flag o.st.env) then .ok o
        else (update.run o.st).map fun out => ⟨out.st.drop update.ext, o.ext.trans out.ext⟩ := by
  unfold TRun.seq
  cases body σ with
  | error e => rfl
  | ok o =>
    show ((Prog.cons _ .nil).run o.st).map _ = _
    rw [guardedUpdate_run]
    dsimp only
    split
    · rfl
    · generalize update.run o.st = r; cases r <;> rfl
/-- The spliced emitted `for` iteration (`loopFinish`: `body' ++ [if (!exits) update]`): the body
program joined with the exit-guarded update runs as `for_iteration`. -/
theorem for_spliced (earlier : List (Idx Γ₁ (.val .bool))) (last : Idx Γ₁ (.val .bool)) {Γ₂ : Ctx}
    (body : Prog C Γ Γ₁) (update : Prog C Γ₁ Γ₂) (σ : State C Γ) :
    (body.join (Prog.cons (.ite (orderedExitGuard earlier (notB (.simple (.local last)))) update .nil)
        .nil)).run σ =
      match body.run σ with
      | .error e => .error e
      | .ok o => if (earlier ++ [last]).any (fun flag => TEnv.get flag o.st.env) then .ok o
        else (update.run o.st).map fun out => ⟨out.st.drop update.ext, o.ext.trans out.ext⟩ := by
  rw [Solidity.DeferredSource.join_run]
  exact for_iteration earlier last body.runR update σ
/-- The same with the per-iteration continue flag declared first (`bool cnt = false;`): the body
and the guarded update run above it, the flag live in both. -/
theorem for_spliced_cnt (name : Var) (earlier : List (Idx Γ₁ (.val .bool))) (last : Idx Γ₁ (.val .bool))
    {Γ₂ : Ctx} (body : Prog C (.val .bool :: Γ) Γ₁) (update : Prog C Γ₁ Γ₂) (σ : State C Γ) :
    (Prog.cons (.declLocal .bool name (some (.simple (.bool false)))) (body.join
        (Prog.cons (.ite (orderedExitGuard earlier (notB (.simple (.local last)))) update .nil) .nil))).run σ =
      (match body.run (σ.push (t := .val .bool) false) with
      | .error e => .error e
      | .ok o => if (earlier ++ [last]).any (fun flag => TEnv.get flag o.st.env) then .ok o
        else (update.run o.st).map fun out => ⟨out.st.drop update.ext, o.ext.trans out.ext⟩ :
        TRes (Solidity.Out C σ.H Γ₁)).map fun out => ⟨out.st, (List.prefix_refl _).trans out.ext⟩ := by
  rw [declFlag_run, for_spliced]
  cases body.run (σ.push (t := .val .bool) false) <;> rfl
/-- The bare spliced iteration (no exit: `body' ++ update`). -/
theorem for_spliced_bare {Γ₂ : Ctx} (body : Prog C Γ Γ₁) (update : Prog C Γ₁ Γ₂) (σ : State C Γ) :
    (body.join update).run σ =
      match body.run σ with
      | .error e => .error e
      | .ok o => (update.run o.st).map fun out => ⟨out.st, o.ext.trans out.ext⟩ := by
  rw [Solidity.DeferredSource.join_run]
  exact for_iteration_bare body.runR update.runR σ
/-- A block of an initializer and a loop: the initializer's failure, or the loop, its locals dropped. -/
theorem for_block {Γ₀ : Ctx} (h0 : Ext Γ₀ Γ) (init : TStep C Γ₀ Γ) (loop : TStep C Γ Γ) (σ : State C Γ₀) :
    TRun.block h0 (TRun.seq init loop) σ =
      match init σ with
      | .error e => .error e
      | .ok o => (loop o.st).map fun o' => ⟨o'.st.drop h0, o.ext.trans o'.ext⟩ := by
  unfold TRun.block TRun.seq
  cases init σ with
  | error e => rfl
  | ok o => dsimp only; generalize loop o.st = r; cases r <;> rfl
/-- The runtime continue flag across an iteration: declared `false` above the loop state each time
(`declFlag_run`), live for the rest of the body, forgotten by the iteration's drop (`again`). -/
theorem cnt_iteration (name : Var) (c : Val C Γ .bool) (rest : Prog C (.val .bool :: Γ) Γ₁) (σ : State C Γ) :
    TRun.loop c (Prog.cons (.declLocal .bool name (some (.simple (.bool false)))) rest).ext
        (Prog.cons (.declLocal .bool name (some (.simple (.bool false)))) rest).runR σ =
      intHead false (c.evalT σ) (.ok ⟨σ, List.prefix_refl _⟩)
        (again c (Prog.cons (.declLocal .bool name (some (.simple (.bool false)))) rest).ext
          (Prog.cons (.declLocal .bool name (some (.simple (.bool false)))) rest).runR
          ((rest.run (σ.push (t := .val .bool) false)).map fun out =>
            ⟨out.st, (List.prefix_refl _).trans out.ext⟩)) := by
  rw [loop_unfold]
  exact congrArg (intHead false _ _ <| again c _ _ ·) (declFlag_run name false rest σ)
end Intrinsic

/-! ## Allocation counter -/
section Counter
open Solidity.LowerKernel
open Pipeline.Allocation.LoopCounter (lowerLoop_preserves_flags lowerList_preserves_flags)

/-- The lowerer's fresh-name counter composed across a loop and the statements after it: the locals
are unchanged, the counter only grows from the loop's floor, and the memo is unchanged. -/
theorem counter_compose [FreshNames] (rs : Option (List String)) (loop out : RawStmt)
    (rest outRest : List RawStmt) (ab ab' : List Abrupt) (fl fl' fl'' : LoopFlags) (scope : ElabScope)
    (before mid after : ECtx × Nat) (memo memo' memo'' : CallMemo)
    (first : ((((lowerLoop rs loop).run fl).run scope).run before).run memo = .ok ((((out, ab), fl'), mid), memo'))
    (second : ((((lowerList rs rest).run fl').run scope).run mid).run memo' =
      .ok ((((outRest, ab'), fl''), after), memo'')) :
    after.1 = before.1 ∧ before.2 ≤ mid.2 ∧ mid.2 ≤ after.2 ∧ memo'' = memo := by
  obtain ⟨l1, c1, m1⟩ := lowerLoop_preserves_flags rs loop out ab fl fl' scope before mid memo memo' first
  obtain ⟨l2, c2, m2⟩ := lowerList_preserves_flags rs rest outRest ab' fl' fl'' scope mid after memo' memo'' second
  exact ⟨l2.trans l1, c1, c2, m2.trans m1⟩
/-- The counter inside one loop (`loopFinish` over the production body lowering `lowerList`): the
body is lowered first, from the loop's incoming counter and locals with its flags set; the counter
grows to the body's end, then through the emitted flags, guards and heads to the loop's end; locals
and memo are kept throughout (`LoopCounter.loopFinish_counter_split`). -/
theorem counter_order [FreshNames] (rs : Option (List String)) (spec : RawLoopSpec) (c : RawExpr)
    (init upd body : List RawStmt) (isDo : Bool) (fl fl' : LoopFlags) (scope : ElabScope)
    (before after : ECtx × Nat) (memo memo' : CallMemo) (out : RawStmt × List Abrupt)
    (run : loopFinish spec c init upd isDo (lowerList rs body) fl scope before memo =
      .ok (((out, fl'), after), memo')) :
    ∃ lowered flMid mid memoMid,
      lowerList rs body { ret := if !fl.inLoop then none else fl.ret, inLoop := true } scope before memo =
        .ok (((lowered, flMid), mid), memoMid) ∧
      mid.1 = before.1 ∧ before.2 ≤ mid.2 ∧ memoMid = memo ∧ after.1 = mid.1 ∧ mid.2 ≤ after.2 ∧
      memo' = memoMid :=
  Pipeline.Allocation.LoopCounter.loopFinish_counter_split spec c init upd isDo _
    (fun fl scope before memo value fl' after memo' h =>
      lowerList_preserves_flags rs body value.1 value.2 fl fl' scope before after memo memo' h)
    fl fl' scope before after memo memo' out run
end Counter

/-! ## Composition -/
section Compose
variable {E : Env} {Γ Δ : RCtx} {α β : Type}
/-- One body result on both sides. The body enters only as `bodySimulation`; a case split on the
Source outcome through the real restore (`resume`); the intrinsic continuation `againI` is abstract. -/
theorem compose_body (Rel : SrcResult E Γ Γ → TRes β → Prop) (BodyRel : SrcResult E Γ Δ → TRes α → Prop)
    (againS : Again E Γ) (againI : TRes α → TRes β) (src : SrcResult E Γ Δ) (int : TRes α)
    (bodySimulation : BodyRel src int)
    (failed : ∀ why after, BodyRel (.error why, after) int → Rel (.error why, after) (againI int))
    (normal : ∀ l restored after, l.restore Γ = .ok restored → BodyRel (.ok (.normal l), after) int →
      Rel (againS restored after) (againI int))
    (scope : ∀ l why after, l.restore Γ = .error why → BodyRel (.ok (.normal l), after) int →
      Rel (.error (.source why), after) (againI int))
    (continued : ∀ l after, BodyRel (.ok (.cont l), after) int → Rel (againS l after) (againI int))
    (broke : ∀ l after, BodyRel (.ok (.brk l), after) int → Rel (.ok (.normal l), after) (againI int))
    (returned : ∀ l after, BodyRel (.ok (.ret l), after) int → Rel (.ok (.ret l), after) (againI int)) :
    Rel (resume againS src) (againI int) := by
  rcases src with ⟨why | out, after⟩
  · exact failed why after bodySimulation
  · cases out with
    | normal l =>
      simp only [resume]
      rcases hr : l.restore Γ with why | restored
      · exact scope l why after hr bodySimulation
      · exact normal l restored after hr bodySimulation
    | cont l => exact continued l after bodySimulation
    | brk l => exact broke l after bodySimulation
    | ret l => exact returned l after bodySimulation
/-- One loop head on both sides with no exit flag set, under `GuardAgree` (both condition reads
decide the same Boolean or both fail): failure against failure, `false` leaves (Source at the
post-condition locals and state), `true` enters both bodies. -/
theorem compose_head (Rel : SrcResult E Γ Γ → TRes β → Prop) (g : GuardOutcome E Γ) (read : TRes Bool)
    (enterS : Again E Γ) (stay enterI : TRes β) (agree : ControlBranch.GuardAgree g read)
    (failed : ∀ why after e, g = .failed why after → read = .error e → Rel (.error why, after) (.error e))
    (exit : ∀ next after, g = .decided false next after → read = .ok false →
      Rel (.ok (.normal next), after) stay)
    (enter : ∀ next after, g = .decided true next after → read = .ok true → Rel (enterS next after) enterI) :
    Rel (headOutcome g enterS) (intHead false read stay enterI) := by
  unfold intHead
  rcases g with ⟨b, next, after⟩ | ⟨why, after⟩ <;> rcases read with e | b' <;>
    simp only [ControlBranch.GuardAgree] at agree
  · subst agree; cases b
    · exact exit next after rfl rfl
    · exact enter next after rfl rfl
  · exact failed why after e rfl rfl
end Compose

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration
