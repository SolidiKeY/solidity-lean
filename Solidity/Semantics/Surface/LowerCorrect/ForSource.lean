import Solidity.Semantics.Surface.Run

/-!
# The source `for` loop, turn by turn

Facts about `XRun.loop` alone, the run of a surface `for`/`while`; no
lowering appears here.  Below, `o` is where the turn starts and
`oc`, `ob`, `ou` are the outcomes of the condition's prefix, the body and the
update.

* **The turn.**  `XRun.forTurn` is one turn, `XRun.forGoes` the test that the
  stop flag is `.go`.  `XRun.loop_eq_leave_run`: the loop is `XRun.leave` of
  `TLoop.run` on them from the start state and `.go`.
* **How a turn goes**, one equation each:
  - `XRun.forTurn_pre_halt`: the prefix halts;
  - `XRun.forTurn_cond_halt`: the condition halts;
  - `XRun.forTurn_cond_false`: the condition is false, `.done`;
  - `XRun.forTurn_body_halt`: the body halts;
  - `XRun.forTurn_normal`, `XRun.forTurn_cont`: the body ends normally or by
    `continue` and the update runs, `.go`;
  - `XRun.forTurn_normal_upd_halt`, `XRun.forTurn_cont_upd_halt`: the update
    halts;
  - `XRun.forTurn_stop`: a body that stops the loop ends the turn, without
    the update; so in the next two;
  - `XRun.forTurn_brk`: the body breaks, `.done`, without the update;
  - `XRun.forTurn_ret`: the body returns, `.ret`, without the update.
* **Steps of the loop.**  `XRun.forStep_ok`, `XRun.forStep_halt`: from `.go`
  a step is the turn.  `XRun.forStep_stopped`, `XRun.forRun_stopped`: from
  another flag no turn is run and the loop ends where it is.
* **Leaving.**  `XRun.leave_ret`, `XRun.leave_done`, `XRun.leave_halt`.
* **The body.**  `XRun.loop_congr_body`: a body that agrees on every state
  gives the same loop.

A halt includes divergence (`THalt`).  `Out.cat` composes the heap growth of
the parts and `Out.drop` pops the locals of the part that ended.
-/

namespace Solidity.XRun

variable {C : Contract} {Γ Γc Γ₁ Γu : Ctx} {H : HTy}

/-! ## The turn -/

/-- One turn of `for (; c; u) body` from `x.1`: the condition, the body, the
update.  The flag says whether the loop goes on; the flag `x.2` a turn starts
from is not read. -/
def forTurn (hc : Ext Γ Γc) (pre : TStep C Γ Γc) (c : Val C Γc .bool) (h₁ : Ext Γ Γ₁)
    (body : XStep C Γ Γ₁) (hu : Ext Γ Γu) (u : TStep C Γ Γu) (x : Out C H Γ × Stop) :
    TRes (Out C H Γ × Stop) := do
  let (o, b) ← cond hc pre c x.1
  if b then
    let (o', k) ← turn h₁ body o
    match k with
    | .go => do pure (← upd hu u o', .go)
    | k => pure (o', k)
  else pure (o, .done)

/-- A loop goes on while its stop flag is `.go`. -/
def forGoes (x : Out C H Γ × Stop) : TRes Bool := .ok (x.2 == .go)

variable {hc : Ext Γ Γc} {pre : TStep C Γ Γc} {c : Val C Γc .bool} {h₁ : Ext Γ Γ₁}
  {body : XStep C Γ Γ₁} {hu : Ext Γ Γu} {u : TStep C Γ Γu}

/-- **The loop is `TLoop.run` on its turn**, from the start state and `.go`. -/
theorem loop_eq_leave_run (σ : State C Γ) :
    loop hc pre c h₁ body hu u σ =
      leave (TLoop.run (forTurn hc pre c h₁ body hu u) forGoes
        (⟨σ, List.prefix_refl _⟩, .go)) := rfl

/-! ## How a turn goes -/

section Turn

variable {o : Out C H Γ} {k : Stop} {e : THalt}

/-- The prefix halts: so does the turn. -/
theorem forTurn_pre_halt (hp : pre o.st = .error e) :
    forTurn hc pre c h₁ body hu u (o, k) = .error e := by
  simp only [forTurn, cond, hp, bind, Except.bind]

variable {oc : Out C o.st.H Γc} (hp : pre o.st = .ok oc)
include hp

/-- The condition halts: so does the turn. -/
theorem forTurn_cond_halt (hv : c.evalT oc.st = .error e) :
    forTurn hc pre c h₁ body hu u (o, k) = .error e := by
  simp only [forTurn, cond, hp, hv, bind, Except.bind]

variable {v : PrimTy.bool.Denote} (hv : c.evalT oc.st = .ok v)
include hv

/-- The condition is false: the turn ends the loop, the prefix's locals
popped. -/
theorem forTurn_cond_false (hb : boolT v = false) :
    forTurn hc pre c h₁ body hu u (o, k) = .ok (Out.drop hc (o.cat oc), .done) := by
  simp only [forTurn, cond, hp, hv, hb, bind, Except.bind, pure, Except.pure,
    Bool.false_eq_true, if_false]

variable (hb : boolT v = true)
include hb

/-- The body halts: so does the turn. -/
theorem forTurn_body_halt (hs : body (Out.drop hc (o.cat oc)).st = .error e) :
    forTurn hc pre c h₁ body hu u (o, k) = .error e := by
  simp only [forTurn, cond, turn, hp, hv, hb, hs, bind, Except.bind, pure, Except.pure,
    if_true, Except.map]

/-- A body that stops the loop ends the turn, the update not run. -/
theorem forTurn_stop {x : Out C H Γ × Stop}
    (hs : turn h₁ body (Out.drop hc (o.cat oc)) = .ok x) (hx : x.2 ≠ .go) :
    forTurn hc pre c h₁ body hu u (o, k) = .ok x := by
  obtain ⟨o', k'⟩ := x
  cases k' with
  | go => exact absurd rfl hx
  | _ => simp only [forTurn, cond, hp, hv, hb, hs, bind, Except.bind, pure, Except.pure, if_true]

/-- The body breaks: the turn ends the loop, the update not run. -/
theorem forTurn_brk {ob : Out C (Out.drop hc (o.cat oc)).st.H Γ}
    (hs : body (Out.drop hc (o.cat oc)).st = .ok (.jump .brk ob)) :
    forTurn hc pre c h₁ body hu u (o, k) =
      .ok ((Out.drop hc (o.cat oc)).cat ob, .done) :=
  forTurn_stop hp hv hb (by simp only [turn, hs, Except.map]) nofun

/-- The body returns: the turn ends the loop by `.ret`, the update not run. -/
theorem forTurn_ret {ob : Out C (Out.drop hc (o.cat oc)).st.H Γ}
    (hs : body (Out.drop hc (o.cat oc)).st = .ok (.jump .ret ob)) :
    forTurn hc pre c h₁ body hu u (o, k) =
      .ok ((Out.drop hc (o.cat oc)).cat ob, .ret) :=
  forTurn_stop hp hv hb (by simp only [turn, hs, Except.map]) nofun

section Normal

variable {ob : Out C (Out.drop hc (o.cat oc)).st.H Γ₁}
  (hs : body (Out.drop hc (o.cat oc)).st = .ok (.normal ob))
include hs

/-- The body ends normally and the update runs: the loop goes on, the locals
of the prefix, the body and the update popped. -/
theorem forTurn_normal {ou : Out C (Out.drop h₁ ((Out.drop hc (o.cat oc)).cat ob)).st.H Γu}
    (ht : u (Out.drop h₁ ((Out.drop hc (o.cat oc)).cat ob)).st = .ok ou) :
    forTurn hc pre c h₁ body hu u (o, k) =
      .ok (Out.drop hu ((Out.drop h₁ ((Out.drop hc (o.cat oc)).cat ob)).cat ou), .go) := by
  simp only [forTurn, cond, turn, upd, hp, hv, hb, hs, ht, bind, Except.bind, pure,
    Except.pure, if_true, Except.map]

/-- The body ends normally and the update halts: so does the turn. -/
theorem forTurn_normal_upd_halt
    (ht : u (Out.drop h₁ ((Out.drop hc (o.cat oc)).cat ob)).st = .error e) :
    forTurn hc pre c h₁ body hu u (o, k) = .error e := by
  simp only [forTurn, cond, turn, upd, hp, hv, hb, hs, ht, bind, Except.bind, pure,
    Except.pure, if_true, Except.map]

end Normal

section Continue

variable {ob : Out C (Out.drop hc (o.cat oc)).st.H Γ}
  (hs : body (Out.drop hc (o.cat oc)).st = .ok (.jump .cont ob))
include hs

/-- The body continues and the update runs: the loop goes on.  The jump has
popped the body's locals already; those of the prefix and the update are
popped here. -/
theorem forTurn_cont {ou : Out C ((Out.drop hc (o.cat oc)).cat ob).st.H Γu}
    (ht : u ((Out.drop hc (o.cat oc)).cat ob).st = .ok ou) :
    forTurn hc pre c h₁ body hu u (o, k) =
      .ok (Out.drop hu (((Out.drop hc (o.cat oc)).cat ob).cat ou), .go) := by
  simp only [forTurn, cond, turn, upd, hp, hv, hb, hs, ht, bind, Except.bind, pure,
    Except.pure, if_true, Except.map]

/-- The body continues and the update halts: so does the turn. -/
theorem forTurn_cont_upd_halt (ht : u ((Out.drop hc (o.cat oc)).cat ob).st = .error e) :
    forTurn hc pre c h₁ body hu u (o, k) = .error e := by
  simp only [forTurn, cond, turn, upd, hp, hv, hb, hs, ht, bind, Except.bind, pure,
    Except.pure, if_true, Except.map]

end Continue

end Turn

/-! ## Steps of the loop -/

section Step

variable {f : Out C H Γ × Stop → TRes (Out C H Γ × Stop)} {o : Out C H Γ}

/-- From `.go` a turn that ends is the loop's step. -/
theorem forStep_ok {x : Out C H Γ × Stop} (h : f (o, .go) = .ok x) :
    TLoop.step f forGoes (o, .go) = .inl x := by
  simp only [TLoop.step, forGoes, beq_self_eq_true, h]

/-- From `.go` a turn that halts ends the loop with its halt. -/
theorem forStep_halt {e : THalt} (h : f (o, .go) = .error e) :
    TLoop.step f forGoes (o, .go) = .inr (.error e) := by
  simp only [TLoop.step, forGoes, beq_self_eq_true, h]

/-- **From a flag other than `.go` no turn is run**: whatever the turn `f`,
the step is done where it is. -/
theorem forStep_stopped {k : Stop} (h : k ≠ .go) :
    TLoop.step f forGoes (o, k) = .inr (.ok (o, k)) := by
  simp only [TLoop.step, forGoes, beq_eq_false_iff_ne.mpr h]

/-- So the loop ends there, whatever the turn `f`. -/
theorem forRun_stopped {k : Stop} (h : k ≠ .go) :
    TLoop.run f forGoes (o, k) = .ok (o, k) :=
  TLoop.run_of_iterN (n := 1) (by simp only [TLoop.iterN, forStep_stopped h])

end Step

/-! ## Leaving -/

/-- A loop ended by `return` passes the `return` on. -/
theorem leave_ret (o : Out C H Γ) : leave (.ok (o, .ret)) = .ok (.jump .ret o) := rfl

/-- A loop ended by a false condition or `break` ends normally. -/
theorem leave_done (o : Out C H Γ) : leave (.ok (o, .done)) = .ok (.normal o) := rfl

/-- A loop that halts passes the halt on. -/
theorem leave_halt (e : THalt) :
    leave (.error e : TRes (Out C H Γ × Stop)) = .error e := rfl

/-! ## The body -/

/-- **The loop reads its body only as a function of the state**: one that
agrees with it on every state gives the same loop. -/
theorem loop_congr_body {body' : XStep C Γ Γ₁} (h : ∀ σ, body σ = body' σ) :
    loop hc pre c h₁ body hu u = loop hc pre c h₁ body' hu u := by
  rw [show body = body' from funext h]

end Solidity.XRun

/-! ## Axioms -/

/-- info: 'Solidity.XRun.loop_eq_leave_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loop_eq_leave_run
/-- info: 'Solidity.XRun.forTurn_pre_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_pre_halt
/-- info: 'Solidity.XRun.forTurn_cond_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_cond_halt
/-- info: 'Solidity.XRun.forTurn_cond_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_cond_false
/-- info: 'Solidity.XRun.forTurn_body_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_body_halt
/-- info: 'Solidity.XRun.forTurn_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_stop
/-- info: 'Solidity.XRun.forTurn_brk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_brk
/-- info: 'Solidity.XRun.forTurn_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_ret
/-- info: 'Solidity.XRun.forTurn_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_normal
/-- info: 'Solidity.XRun.forTurn_normal_upd_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_normal_upd_halt
/-- info: 'Solidity.XRun.forTurn_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_cont
/-- info: 'Solidity.XRun.forTurn_cont_upd_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forTurn_cont_upd_halt
/-- info: 'Solidity.XRun.forStep_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.forStep_ok
/-- info: 'Solidity.XRun.forStep_halt' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.forStep_halt
/-- info: 'Solidity.XRun.forStep_stopped' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.forStep_stopped
/-- info: 'Solidity.XRun.forRun_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.forRun_stopped
/-- info: 'Solidity.XRun.leave_ret' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.leave_ret
/-- info: 'Solidity.XRun.leave_done' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.leave_done
/-- info: 'Solidity.XRun.leave_halt' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.leave_halt
/-- info: 'Solidity.XRun.loop_congr_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loop_congr_body
