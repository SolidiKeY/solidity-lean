import Solidity.Source.AssumptionV2.StatementTraversal
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes
import Solidity.Correctness.Lowering.Total.Production

/-!
Controls for the exact loop iterations: zero iterations, `break`, `continue`, `return` inside a loop
and a condition failure (Source: the horizon timeout; intrinsic: any failing condition). Source runs
use the closed `family`; intrinsic runs are `Stmt.run` of the emitted loop shape with its flags.
Also: timeout at every horizon against divergence, exhaustion with fuel, and the emitted `for`.
-/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration

open Solidity.Correctness.Lowering.Total (orderedExitGuard)
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch (SrcStmt GuardOutcome)
open Solidity.Source (Env Fr St Glob)
open Solidity.Source.AssumptionV2 (family Program)

section Source
variable {E : Env} (G : Glob E) (F : Fr) (state : St E)

/-- Loop statements over one Boolean local `b`; `whileOf body` is `while (b) body`. -/
abbrev Loop (E : Env) (l : Bool) := SrcStmt E [] false ⟨l, false⟩ [.bool] [.bool]
def whileOf (body : Loop E true) : Loop E false := .whileLoop (.local .here) body
/-- The run of a loop statement over `b` at horizon `n`. -/
abbrev runAt (n : Nat) (s : Loop E false) (b : Bool) :=
  ((family G (Program.legacy G.prog) none n).statement F true [] [] 0 none s (.cons (.bool b) .nil)).run
    (.nil, state)

/-- Zero iterations; `break` ends normally; `return` inside the loop is the loop's `return`;
`do continue; while (b)` passes the `continue` to the condition; `while (true) continue;` uses one
horizon per visit and ends in the ordinary timeout. -/
theorem source_outcomes :
    runAt G F state 8 (whileOf (.legacy .skip)) false = (.ok (.normal (.cons (.bool false) .nil)), (.nil, state)) ∧
    runAt G F state 8 (whileOf (.legacy .brk)) true = (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) ∧
    runAt G F state 8 (whileOf (.legacy (.ret rfl))) true = (.ok (.ret (.cons (.bool true) .nil)), (.nil, state)) ∧
    runAt G F state 8 (.doWhile (.legacy .cont) (.local .here)) false =
      (.ok (.normal (.cons (.bool false) .nil)), (.nil, state)) ∧
    runAt G F state 8 (whileOf (.legacy .cont)) true = (.error (.source .timeout), (.nil, state)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `do break; while (b)` through `family_do`/`do_run`; `for (; b; ) break` through `family_for`/`for_run`,
its visit through `family_loop`/`for_iter_run`. Condition failure: at horizon 1 the condition is read
at horizon 0, which times out (`family_while`, `while_run`). -/
theorem source_do_for :
    runAt G F state (1 + 1) (.doWhile (.legacy .brk) (.local .here)) true =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) ∧
    runAt G F state (2 + 1) (.forLoop (.legacy .skip) (.some (.local .here)) .none (.legacy .brk)) true =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) ∧
    ((family G (Program.legacy G.prog) none 2).loop F true [] [] 0 none (.some (.local .here)) .none
      (.legacy .brk : Loop E true) (.cons (.bool true) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) ∧
    runAt G F state (0 + 1) (whileOf (.legacy .brk)) true = (.error (.source .timeout), (.nil, state)) := by
  unfold runAt whileOf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [family_do F 0 none [] [] _ G _ none 1 true _ _ _ rfl, do_run]
    rfl
  · rw [family_for F 0 none [] [] _ G _ none 2 true _ _ _ _ _ (.decorated _ _ _ _), for_run]
    rfl
  · rw [family_loop, for_iter_run]
    rfl
  · rw [family_while F 0 none [] [] _ G _ none 0 true _ _ _ (.decorated _ _), while_run]
    rfl

/-- Horizon-indexed visits: `do continue; while (b)` ends at the condition read one horizon down
(`do_at`); `for (; b; ) continue;` over `b = true` runs out of horizon (`for_at`). -/
theorem source_at :
    runAt G F state (1 + 1) (.doWhile (.legacy .cont) (.local .here)) false =
      (.ok (.normal (.cons (.bool false) .nil)), (.nil, state)) ∧
    ((family G (Program.legacy G.prog) none (1 + 1)).loop F true [] [] 0 none (.some (.local .here)) .none
      (.legacy .cont : Loop E true) (.cons (.bool true) .nil)).run (.nil, state) =
      (.error (.source .timeout), (.nil, state)) := by
  unfold runAt
  refine ⟨?_, ?_⟩
  · rw [do_at]
    rfl
  · rw [for_at]
    rfl
/-- Source non-termination: `while (true) continue;` (over `b = true`) times out at every horizon. -/
theorem source_diverges : ∀ n, runAt G F state n (whileOf (.legacy .cont)) true =
    (.error (.source .timeout), (.nil, state))
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := source_diverges (n + 1)
    unfold runAt whileOf at ih ⊢
    rw [while_at]
    exact ih

/-- The same from the invariant `b = true` at the unchanged state (`while_timeout`). -/
theorem source_timeout_invariant (n : Nat) :
    (runAt G F state n (whileOf (.legacy .cont)) true).1 = .error (.source .timeout) :=
  while_timeout F 0 none [] [] G (Program.legacy G.prog) none true (.local .here) (.legacy .cont)
    (fun l s => l = .cons (.bool true) .nil ∧ s = (.nil, state))
    (fun m l s hp => by
      obtain ⟨rfl, rfl⟩ := hp
      cases m with
      | zero => exact rfl
      | succ m => exact ⟨rfl, rfl⟩) n _ _ ⟨rfl, rfl⟩

/-- `do continue; while (b)` and `for (; b; ) continue;` over `b = true` time out at every horizon
from the invariant `b = true` at the unchanged state (`do_timeout`, `for_timeout`). -/
theorem source_timeout_do_for (n : Nat) :
    (runAt G F state n (.doWhile (.legacy .cont) (.local .here)) true).1 = .error (.source .timeout) ∧
    (((family G (Program.legacy G.prog) none n).loop F true [] [] 0 none (.some (.local .here)) .none
      (.legacy .cont : Loop E true) (.cons (.bool true) .nil)).run (.nil, state)).1 =
      .error (.source .timeout) :=
  ⟨do_timeout F 0 none [] [] G (Program.legacy G.prog) none true (.legacy .cont) (.local .here)
    (fun l s => l = .cons (.bool true) .nil ∧ s = (.nil, state))
    (fun m l s hp => by
      obtain ⟨rfl, rfl⟩ := hp
      cases m with
      | zero => exact rfl
      | succ m => exact ⟨rfl, rfl⟩) n _ _ ⟨rfl, rfl⟩,
  for_timeout F 0 none [] [] G (Program.legacy G.prog) none true (.some (.local .here)) .none
    (.legacy .cont) (fun l s => l = .cons (.bool true) .nil ∧ s = (.nil, state))
    (fun m l s hp => by
      obtain ⟨rfl, rfl⟩ := hp
      cases m with
      | zero => exact rfl
      | succ m => exact ⟨rfl, rfl⟩) n _ _ ⟨rfl, rfl⟩⟩

/-- A reverting condition: `while (assert(false) == assert(false)) break;` halts with the `assert`
panic before the body (`while_at`; the legacy pipeline fixes the operand order); `{ while (b) return; b = false; }`: the `return` inside the loop
passes the loop and skips the statement after it. -/
theorem source_revert_return :
    runAt { G with pipeline := .legacy } F state (7 + 1) (.whileLoop (.compare .eq (.builtin .assert (.cons (.bool false) .nil) rfl)
        (.builtin .assert (.cons (.bool false) .nil) rfl)) (.legacy .brk)) true =
      (.error (.source (.revert (Solidity.Source.panicData .assert))), (.nil, state)) ∧
    runAt G F state 8 (.legacy (.block (.stmt (.whileLoop (.local .here) (.ret rfl))
        (.stmt (.expr (.assign (.local .here) (.bool false))) .nil)))) true =
      (.ok (.ret (.cons (.bool true) .nil)), (.nil, state)) := by
  refine ⟨?_, rfl⟩
  unfold runAt
  rw [while_at]
  rfl
end Source

section Intrinsic
variable {C : Contract}

/-- The body of `while (!brk && true) { brk = true; }` and of
`while (!brk && !ret && true) { ret = true; }`. -/
def setTop {Γ : Ctx} : Prog C (.val .bool :: Γ) (.val .bool :: Γ) :=
  .cons (.assignLocal .here (.simple (.bool true))) .nil
def setFalse : Prog C [.val .bool] [.val .bool] :=
  .cons (.assignLocal .here (.simple (.bool false))) .nil
/-- `while (b) { bool cnt = false; b = false; cnt = true; if (!cnt) { b = true; } }` -/
def continueBody : Prog C [.val .bool] [.val .bool, .val .bool] :=
  .cons (.declLocal .bool (.user "cnt") (some (.simple (.bool false))))
    (.cons (.assignLocal (.there .here) (.simple (.bool false)))
      (.cons (.assignLocal .here (.simple (.bool true)))
        (.cons (.ite (Solidity.Correctness.Lowering.Loops.notB (.simple (.local .here)))
          (.cons (.assignLocal (.there .here) (.simple (.bool true))) .nil) .nil) .nil)))

/-- Zero iterations: a `false` condition leaves the state unchanged. Condition failure: with no exit
flag set the loop halts as its condition does. A body that exhausts exhausts the loop. -/
theorem intrinsic_head {Γ Γ₁ : Ctx} (cond : Val C Γ .bool) (body : Prog C Γ Γ₁) (σ : State C Γ)
    (e : THalt) (failed : cond.evalT σ = .error e) :
    Stmt.run σ (.loop .auto (orderedExitGuard [] (.simple (.bool false))) body) = .ok ⟨σ, List.prefix_refl _⟩ ∧
    Stmt.run σ (.loop .auto (orderedExitGuard [] cond) body) = .error e ∧
    Stmt.run σ (.loop .auto (orderedExitGuard [] (.simple (.bool true)))
      (.cons .assumeFalse .nil : Prog C Γ Γ)) = .error .exhausted := by
  refine ⟨(lowered_unfold [] _ body.ext body.runR σ).trans rfl, ?_, (lowered_unfold [] _ _ _ σ).trans rfl⟩
  show TRun.loop _ body.ext body.runR σ = _
  rw [lowered_unfold, failed]
  rfl

/-- `break`: the flag set by the body ends the loop at the next head, flag retained. `return`
inside the loop: the second ordered flag ends it, the break flag clear. -/
theorem intrinsic_exits (σ : State C []) :
    Stmt.run (σ.push (t := .val .bool) false)
        (.loop .auto (orderedExitGuard [.here] (.simple (.bool true))) setTop) =
      .ok ⟨σ.push (t := .val .bool) true, List.prefix_refl _⟩ ∧
    Stmt.run ((σ.push (t := .val .bool) false).push (t := .val .bool) false)
        (.loop .auto (orderedExitGuard [.there .here, .here] (.simple (.bool true))) setTop) =
      .ok ⟨(σ.push (t := .val .bool) false).push (t := .val .bool) true, List.prefix_refl _⟩ :=
  ⟨(lowered_unfold [.here] _ setTop.ext setTop.runR _).trans
      (again_exit [.here] _ _ _ ⟨σ.push (t := .val .bool) true, List.prefix_refl _⟩ rfl),
    (lowered_unfold [.there .here, .here] _ setTop.ext setTop.runR _).trans
      (again_exit [.there .here, .here] _ _ _
        ⟨(σ.push (t := .val .bool) false).push (t := .val .bool) true, List.prefix_refl _⟩ rfl)⟩

/-- `continue`: its flag is declared `false` in the iteration and set; the guarded rest (`b = true`,
which would loop again) is skipped, and the flag is dropped with the iteration's locals. -/
theorem intrinsic_continue (σ : State C []) :
    Stmt.run (σ.push (t := .val .bool) true)
        (.loop .auto (orderedExitGuard [] (.simple (.local .here))) continueBody) =
      .ok ⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩ := by
  refine (lowered_unfold [] _ continueBody.ext continueBody.runR _).trans ?_
  show (TRun.loop _ continueBody.ext continueBody.runR (σ.push (t := .val .bool) false)).map _ = _
  rw [lowered_unfold]
  rfl
/-- `do { first = false; } while (false)`: the first flag enters the body, then the condition ends
the loop (`lowered_do_unfold`). An emitted flag declaration and guarded `for` update:
`bool brk = false; if (!brk) { brk = true; }` (`declFlag_run`, `guardedUpdate_run`). -/
theorem intrinsic_do_update (σ : State C []) :
    Stmt.run (σ.push (t := .val .bool) true) (.loop .auto (orderedExitGuard []
        (.binop .or rfl rfl (.simple (.local .here)) (.simple (.bool false)))) setFalse) =
      .ok ⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩ ∧
    ((Prog.cons (.declLocal .bool (.user "brk") (some (.simple (.bool false))))
      (.cons (.ite (orderedExitGuard [] (Solidity.Correctness.Lowering.Loops.notB (.simple (.local .here)))) setTop
        .nil) .nil)).run σ).map
        (fun out => out.st) = .ok (σ.push (t := .val .bool) true) := by
  refine ⟨(lowered_do_unfold [] .here _ setFalse.ext setFalse.runR _).trans ?_, ?_⟩
  · show (TRun.loop _ setFalse.ext setFalse.runR (σ.push (t := .val .bool) false)).map _ = _
    rw [lowered_do_unfold]
    rfl
  · rw [declFlag_run, guardedUpdate_run]
    rfl

/-- Divergence against exhaustion: `while (true) {}` is `diverge`, while the loop whose body exhausts
is `exhausted`, reached at some iteration count (`loop_fuel`). -/
theorem intrinsic_diverges {Γ : Ctx} (σ : State C Γ) :
    Stmt.run σ (.loop .auto (orderedExitGuard [] (.simple (.bool true))) (.nil : Prog C Γ Γ)) =
      .error .diverge ∧
    ∃ n, TLoop.iterN (fun o : Solidity.Out C σ.H Γ => ((Prog.cons .assumeFalse .nil : Prog C Γ Γ).runR
          o.st).map fun o' => ⟨o'.st.drop (Prog.cons .assumeFalse .nil : Prog C Γ Γ).ext, o.ext.trans o'.ext⟩)
        (fun o => (orderedExitGuard [] (.simple (.bool true)) : Val C Γ .bool).evalT o.st) n
        ⟨σ, List.prefix_refl _⟩ = .inr (.error .exhausted) := by
  have ex : TRun.loop (orderedExitGuard [] (.simple (.bool true))) (Prog.cons .assumeFalse .nil :
      Prog C Γ Γ).ext (Prog.cons .assumeFalse .nil : Prog C Γ Γ).runR σ = .error .exhausted :=
    (lowered_unfold [] _ _ _ σ).trans rfl
  exact ⟨loop_diverges _ _ _ (fun _ => True) σ trivial fun τ _ => ⟨rfl, ⟨τ, List.prefix_refl _⟩, rfl, trivial⟩,
    ex ▸ loop_fuel _ _ _ σ (by rw [ex]; exact fun h => nomatch h)⟩

/-- The lowered shape of `for (; b; b = false) { break; }`: `while (!brk && b) { brk = true;
if (!brk) { b = false; } }`. -/
def forBody : Prog C [.val .bool, .val .bool] [.val .bool, .val .bool] :=
  .cons (.assignLocal .here (.simple (.bool true)))
    (.cons (.ite (orderedExitGuard [] (Solidity.Correctness.Lowering.Loops.notB (.simple (.local .here))))
      (.cons (.assignLocal (.there .here) (.simple (.bool false))) .nil) .nil) .nil)
/-- The `break` skips the guarded update (`for_iteration`): `b` stays `true` and the flag ends the loop. -/
theorem intrinsic_for (σ : State C []) :
    Stmt.run ((σ.push (t := .val .bool) true).push (t := .val .bool) false)
        (.loop .auto (orderedExitGuard [.here] (.simple (.local (.there .here)))) forBody) =
      .ok ⟨(σ.push (t := .val .bool) true).push (t := .val .bool) true, List.prefix_refl _⟩ := by
  refine (lowered_unfold [.here] _ forBody.ext forBody.runR _).trans ?_
  have iter : ∀ τ, (forBody (C := C)).runR τ = TRun.seq (TRun.assignLocal .here (.simple (.bool true)))
      (Prog.cons (.ite (orderedExitGuard [] (Solidity.Correctness.Lowering.Loops.notB (.simple (.local .here))))
        (.cons (.assignLocal (.there .here) (.simple (.bool false))) .nil) .nil) .nil).runR τ := fun _ => rfl
  rw [iter, for_iteration]
  show (TRun.loop _ forBody.ext forBody.runR ((σ.push (t := .val .bool) true).push (t := .val .bool) true)).map
    _ = _
  rw [lowered_unfold]
  rfl
/-- The spliced emitted iteration of `for (; ; cnt = true) { break; }`: `bool cnt = false; brk = true;`
then `if (!brk) { cnt = true; }`; the set break flag skips the update (`for_spliced_cnt`). -/
theorem intrinsic_spliced (σ : State C []) :
    ((Prog.cons (.declLocal .bool (.user "cnt") (some (.simple (.bool false))))
        ((Prog.cons (.assignLocal (.there .here) (.simple (.bool true))) .nil : Prog C [.val .bool, .val .bool] _).join
          (Prog.cons (.ite (orderedExitGuard [] (Solidity.Correctness.Lowering.Loops.notB
            (.simple (.local (.there .here))))) (setTop (C := C)) .nil) .nil))).run
        (σ.push (t := .val .bool) false)).map (fun o => o.st) =
      .ok ((σ.push (t := .val .bool) true).push (t := .val .bool) false) := by
  rw [for_spliced_cnt]
  rfl
/-- The block around it: two declarations, the loop, and the declared locals dropped (`for_block`). -/
def forInit : Prog C [] [.val .bool, .val .bool] :=
  .cons (.declLocal .bool (.user "b") (some (.simple (.bool true))))
    (.cons (.declLocal .bool (.user "brk") (some (.simple (.bool false)))) .nil)
theorem intrinsic_for_block (σ : State C []) :
    (TRun.block (forInit (C := C)).ext (TRun.seq forInit.runR
        (TRun.loop (orderedExitGuard [.here] (.simple (.local (.there .here)))) (forBody (C := C)).ext forBody.runR))
      σ).map (fun o => o.st) = .ok σ := by
  rw [for_block]
  show ((Stmt.run ((σ.push (t := .val .bool) true).push (t := .val .bool) false) (.loop .auto _ forBody)).map
    _).map _ = _
  rw [intrinsic_for]
  rfl

/-- `for (; b; b = false) { b = true; }` with no exit: `while (b) { b = true; b = false; }`, unguarded
(`for_iteration_bare`); and a zero-iteration loop from its fuel (`loop_of_fuel`). -/
def bareBody : Prog C [.val .bool] [.val .bool] :=
  .cons (.assignLocal .here (.simple (.bool true))) (.cons (.assignLocal .here (.simple (.bool false))) .nil)
theorem intrinsic_for_bare (σ : State C []) :
    Stmt.run (σ.push (t := .val .bool) true) (.loop .auto (orderedExitGuard [] (.simple (.local .here))) bareBody) =
      .ok ⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩ ∧
    TRun.loop (orderedExitGuard [] (.simple (.local .here))) (bareBody (C := C)).ext bareBody.runR
      (σ.push (t := .val .bool) false) = .ok ⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩ := by
  have iter : ∀ τ, (bareBody (C := C)).runR τ = TRun.seq (TRun.assignLocal .here (.simple (.bool true)))
      (Prog.cons (.assignLocal .here (.simple (.bool false))) .nil).runR τ := fun _ => rfl
  refine ⟨(lowered_unfold [] _ bareBody.ext bareBody.runR _).trans ?_, loop_of_fuel _ _ _ _ 1 _ rfl⟩
  rw [iter, for_iteration_bare]
  show (TRun.loop _ bareBody.ext bareBody.runR (σ.push (t := .val .bool) false)).map _ = _
  rw [lowered_unfold]
  rfl

/-- `while (b) { bool cnt = false; b = false; }` through `cnt_iteration`: the flag is declared above
`b` for the iteration and gone at the next head. -/
def cntRest : Prog C [.val .bool, .val .bool] [.val .bool, .val .bool] :=
  .cons (.assignLocal (.there .here) (.simple (.bool false))) .nil
theorem intrinsic_cnt (σ : State C []) :
    Stmt.run (σ.push (t := .val .bool) true) (.loop .auto (.simple (.local .here))
        (.cons (.declLocal .bool (.user "cnt") (some (.simple (.bool false)))) cntRest)) =
      .ok ⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩ := by
  refine (cnt_iteration (.user "cnt") _ cntRest _).trans ?_
  show (TRun.loop _ (Prog.cons (.declLocal .bool (.user "cnt") (some (.simple (.bool false)))) cntRest).ext
    (Prog.cons (.declLocal .bool (.user "cnt") (some (.simple (.bool false)))) cntRest).runR
    (σ.push (t := .val .bool) false)).map _ = _
  rw [loop_unfold]
  rfl
end Intrinsic

/-- A corollary of `counter_compose`, for any successful lowering of a loop and of what follows it:
the counter after both is at least the counter before the loop. No concrete lowering run is evaluated. -/
theorem counter_floor [FreshNames] (rs : Option (List String)) (loop out : RawStmt)
    (rest outRest : List RawStmt) (ab ab' : List Abrupt) (fl fl' fl'' : LoopFlags) (scope : ElabScope)
    (before mid after : ECtx × Nat) (memo memo' memo'' : CallMemo)
    (first : ((((lowerLoop rs loop).run fl).run scope).run before).run memo = .ok ((((out, ab), fl'), mid), memo'))
    (second : ((((lowerList rs rest).run fl').run scope).run mid).run memo' =
      .ok ((((outRest, ab'), fl''), after), memo'')) : before.2 ≤ after.2 :=
  have h := counter_compose rs loop out rest outRest ab ab' fl fl' fl'' scope before mid after memo memo' memo''
    first second
  Nat.le_trans h.2.1 h.2.2.1

/-- A corollary of `counter_order` for `do { body } while (c)` (`isDo`), for any successful
`loopFinish` run: the body's lowering, run with the loop's flags set, ends at a counter `mid` at or
above the loop's start, and the loop ends at or above `mid`, locals and memo kept. Which name
each emitted flag gets is not stated. No concrete lowering run is evaluated. -/
theorem counter_body_floor [FreshNames] (rs : Option (List String)) (spec : RawLoopSpec) (c : RawExpr)
    (body : List RawStmt) (fl fl' : LoopFlags) (scope : ElabScope) (before after : ECtx × Nat)
    (memo memo' : CallMemo) (out : RawStmt × List Abrupt)
    (run : Solidity.LowerKernel.loopFinish spec c [] [] true (lowerList rs body) fl scope before memo =
      .ok (((out, fl'), after), memo')) :
    ∃ lowered flMid mid,
      lowerList rs body { ret := if !fl.inLoop then none else fl.ret, inLoop := true } scope before memo =
        .ok (((lowered, flMid), mid), memo) ∧
      before.2 ≤ mid.2 ∧ mid.2 ≤ after.2 ∧ after.1 = before.1 ∧ memo' = memo := by
  obtain ⟨lowered, flMid, mid, _, hb, l1, c1, m1, l2, c2, m2⟩ :=
    counter_order rs spec c [] [] body true fl fl' scope before after memo memo' out run
  subst m1
  exact ⟨lowered, flMid, mid, hb, c1, c2, l2.trans l1, m2⟩

/-- `compose_body` with success agreement: a Source `break` against an intrinsic body that sets its
break flag; the loop ends on both sides (`again_exit`). -/
theorem compose_break {E : Env} {C : Contract} (state : St E) (σ : State C []) :
    (∃ x, (resume (Δ := [.bool]) (fun _ s => (.error (.source .timeout), s))
        (.ok (.brk (.cons (.bool true) .nil)), (.nil, state))).1 = .ok x) ↔
      ∃ y, again (orderedExitGuard [.here] (.simple (.bool true))) (setTop (C := C) (Γ := [])).ext
        setTop.runR (setTop.runR (σ.push (t := .val .bool) false)) = .ok y := by
  apply compose_body (fun r o => (∃ x, r.1 = .ok x) ↔ ∃ y, o = .ok y)
    (fun r o => (∃ l s, r = (.ok (.brk l), s)) ∧ ∃ y, o = .ok y) _ _ _ _ ⟨⟨_, _, rfl⟩, _, rfl⟩
  case broke =>
    intro _ _ _
    exact ⟨fun _ => ⟨_, again_exit [.here] _ _ _ ⟨σ.push (t := .val .bool) true, _⟩ rfl⟩, fun _ => ⟨_, rfl⟩⟩
  all_goals (intros; rename_i h; obtain ⟨⟨_, _, h⟩, _⟩ := h; cases h)

/-- `compose_head` with success agreement: both condition reads are `false`, so both sides leave
the loop unchanged (zero iterations, `lowered_unfold`). -/
theorem compose_zero {E : Env} {C : Contract} (state : St E) (σ : State C []) :
    (∃ x, (headOutcome (.decided false (.cons (.bool false) .nil) (.nil, state) : GuardOutcome E [.bool])
        fun _ s => (.error (.source .timeout), s)).1 = .ok x) ↔
      ∃ y, Stmt.run σ (.loop .auto (orderedExitGuard [] (.simple (.bool false))) (.nil : Prog C [] [])) = .ok y := by
  rw [show Stmt.run σ _ = TRun.loop _ (Prog.nil : Prog C [] []).ext Prog.nil.runR σ from rfl, lowered_unfold]
  exact compose_head (fun r o => (∃ x, r.1 = .ok x) ↔ ∃ y, o = .ok y) _ _ _ _ _ rfl
    (fun _ _ _ h => nomatch h) (fun _ _ _ _ => ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩)
    (fun _ _ h => nomatch h)

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration
