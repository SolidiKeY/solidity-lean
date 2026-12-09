import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration

/-!
Controls for the exact loop iterations: zero iterations, `break`, `continue`, `return` inside a loop
and a condition failure (Source: the horizon timeout; intrinsic: any failing condition). Source runs
use the closed `family`; intrinsic runs are `Stmt.run` of the emitted loop shape with its flags.
-/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration

open Solidity.Correctness.Lowering.Total (orderedExitGuard)
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration
open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlBranch (SrcStmt)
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
end Source

section Intrinsic
variable {C : Contract}

/-- The body of `while (!brk && true) { brk = true; }` and of
`while (!brk && !ret && true) { ret = true; }`. -/
def setTop {Γ : Ctx} : Prog C (.val .bool :: Γ) (.val .bool :: Γ) :=
  .cons (.assignLocal .here (.simple (.bool true))) .nil
def setFalse : Prog C [.val .bool] [.val .bool] :=
  .cons (.assignLocal .here (.simple (.bool false))) .nil
/-- `while (b) { bool cnt = false; b = false; cnt = true; }` -/
def continueBody : Prog C [.val .bool] [.val .bool, .val .bool] :=
  .cons (.declLocal .bool (.user "cnt") (some (.simple (.bool false))))
    (.cons (.assignLocal (.there .here) (.simple (.bool false)))
      (.cons (.assignLocal .here (.simple (.bool true))) .nil))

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

/-- `continue` flag plumbing: declared `false` in the iteration, set by the last statement (nothing is
skipped) and dropped with the iteration's locals; the next head reads the condition the body left. -/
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
end Intrinsic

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

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.LoweredLoopIteration
