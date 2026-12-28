import Solidity.Semantics.Surface.Run
import Solidity.Semantics.Surface.LowerCorrect.TurnMatch

/-!
# The turns of the source loops

`XRun.loop` and `XRun.doWhile` are `XRun.leave` of `TLoop.run` on a named
iteration map (`XRun.loopTurn`, `XRun.doTurn`) while the flag is `.go`
(`XRun.goOn`): `XRun.loop_eq`, `XRun.doWhile_eq`, `XStmt.run_loop`,
`XStmt.run_doWhile`.

* The parts of a turn, for both loops: `XRun.cond_*`, `XRun.turn_*`,
  `XRun.upd_*`.
* One turn of each loop, for every way its parts end: `XRun.loopTurn_*` and
  `XRun.doTurn_*` (a `do … while` condition true or false in one equation).
  A turn does not read its flag, so they hold at every flag `k`.
* The flag and the exit, for any iteration map: `XRun.goOn_*`,
  `XRun.step_*`, `XRun.run_ne_go`, `XRun.leave_*`.

Only the source side is here; nothing relates these loops to their lowering.
The last section runs both loops through one `continue` and one `break`.
-/

namespace Solidity

variable {C : Contract}

namespace XRun

variable {Γ Γc Γ₁ Γu : Ctx} {H : HTy}

/-! ## The iteration maps -/

/-- A loop goes on while its flag is `.go`. -/
def goOn (x : Out C H Γ × Stop) : TRes Bool := .ok (x.2 == .go)

/-- One turn of `for (; c; u) body`: the condition, the body, the update. -/
def loopTurn (hc : Ext Γ Γc) (pre : TStep C Γ Γc) (c : Val C Γc .bool)
    (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hu : Ext Γ Γu) (u : TStep C Γ Γu)
    (x : Out C H Γ × Stop) : TRes (Out C H Γ × Stop) := do
  let (o, b) ← cond hc pre c x.1
  if b then
    let (o', k) ← turn h₁ body o
    match k with
    | .go => do pure (← upd hu u o', .go)
    | k => pure (o', k)
  else pure (o, .done)

/-- One turn of `do body while (c)`: the body, the condition. -/
def doTurn (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hc : Ext Γ Γc) (pre : TStep C Γ Γc)
    (c : Val C Γc .bool) (x : Out C H Γ × Stop) : TRes (Out C H Γ × Stop) := do
  let (o', k) ← turn h₁ body x.1
  match k with
  | .go => do
    let (o'', b) ← cond hc pre c o'
    pure (o'', if b then .go else .done)
  | k => pure (o', k)

/-- **A `for` loop is `leave` of the run of its turn**, from the start state. -/
theorem loop_eq (hc : Ext Γ Γc) (pre : TStep C Γ Γc) (c : Val C Γc .bool)
    (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hu : Ext Γ Γu) (u : TStep C Γ Γu) (σ : State C Γ) :
    loop hc pre c h₁ body hu u σ =
      leave (TLoop.run (loopTurn hc pre c h₁ body hu u) goOn (⟨σ, List.prefix_refl _⟩, .go)) :=
  rfl

/-- **A `do … while` loop is `leave` of the run of its turn**, from the start
state. -/
theorem doWhile_eq (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hc : Ext Γ Γc)
    (pre : TStep C Γ Γc) (c : Val C Γc .bool) (σ : State C Γ) :
    doWhile h₁ body hc pre c σ =
      leave (TLoop.run (doTurn h₁ body hc pre c) goOn (⟨σ, List.prefix_refl _⟩, .go)) :=
  rfl

/-! ## The parts of a turn -/

section Parts

variable {hc : Ext Γ Γc} {pre : TStep C Γ Γc} {c : Val C Γc .bool} {h₁ : Ext Γ Γ₁}
  {body : XStep C Γ Γ₁} {hu : Ext Γ Γu} {u : TStep C Γ Γu} {o : Out C H Γ} {e : THalt}

theorem cond_pre_error (hp : pre o.st = .error e) : cond hc pre c o = .error e := by
  simp only [cond, hp, error_bind]

theorem cond_val_error {oc : Out C o.st.H Γc} (hp : pre o.st = .ok oc)
    (hv : c.evalT oc.st = .error e) : cond hc pre c o = .error e := by
  simp only [cond, hp, hv, ok_bind, error_bind]

/-- The condition read: its value, the prefix's locals popped. -/
theorem cond_ok {oc : Out C o.st.H Γc} {b : Bool} (hp : pre o.st = .ok oc)
    (hv : c.evalT oc.st = .ok b) : cond hc pre c o = .ok (Out.drop hc (o.cat oc), b) := by
  simp only [cond, hp, hv, ok_bind]; rfl

theorem turn_error (hb : body o.st = .error e) : turn h₁ body o = .error e := by
  simp only [turn, hb, Except.map]

/-- A body that ends normally: its locals popped, the loop goes on. -/
theorem turn_normal {ob : Out C o.st.H Γ₁} (hb : body o.st = .ok (.normal ob)) :
    turn h₁ body o = .ok (Out.drop h₁ (o.cat ob), .go) := by
  simp only [turn, hb, Except.map]

theorem turn_cont {ob : Out C o.st.H Γ} (hb : body o.st = .ok (.jump .cont ob)) :
    turn h₁ body o = .ok (o.cat ob, .go) := by
  simp only [turn, hb, Except.map]

theorem turn_brk {ob : Out C o.st.H Γ} (hb : body o.st = .ok (.jump .brk ob)) :
    turn h₁ body o = .ok (o.cat ob, .done) := by
  simp only [turn, hb, Except.map]

theorem turn_ret {ob : Out C o.st.H Γ} (hb : body o.st = .ok (.jump .ret ob)) :
    turn h₁ body o = .ok (o.cat ob, .ret) := by
  simp only [turn, hb, Except.map]

theorem upd_error (h : u o.st = .error e) : upd hu u o = .error e := by
  simp only [upd, h, Except.map]

theorem upd_ok {ou : Out C o.st.H Γu} (h : u o.st = .ok ou) :
    upd hu u o = .ok (Out.drop hu (o.cat ou)) := by
  simp only [upd, h, Except.map]

/-! ## One turn of a `for` loop -/

variable {k : Stop}

/-- The prefix halts. -/
theorem loopTurn_pre_error (hp : pre o.st = .error e) :
    loopTurn hc pre c h₁ body hu u (o, k) = .error e := by
  simp only [loopTurn, cond_pre_error hp, error_bind]

section Pre

variable {oc : Out C o.st.H Γc} (hp : pre o.st = .ok oc)
include hp

/-- The condition halts. -/
theorem loopTurn_cond_error (hv : c.evalT oc.st = .error e) :
    loopTurn hc pre c h₁ body hu u (o, k) = .error e := by
  simp only [loopTurn, cond_val_error hp hv, error_bind]

/-- **The condition is false**: the loop is done, the prefix's locals popped. -/
theorem loopTurn_false (hv : c.evalT oc.st = .ok false) :
    loopTurn hc pre c h₁ body hu u (o, k) = .ok (Out.drop hc (o.cat oc), .done) := by
  simp only [loopTurn, cond_ok hp hv, ok_bind]; rfl

variable (hv : c.evalT oc.st = .ok true)
include hv

/-- The body halts. -/
theorem loopTurn_body_error (hb : body (Out.drop hc (o.cat oc)).st = .error e) :
    loopTurn hc pre c h₁ body hu u (o, k) = .error e := by
  simp only [loopTurn, cond_ok hp hv, ok_bind, if_true, turn_error hb, error_bind]

/-- **The body ends normally**, its locals popped, and the update runs. -/
theorem loopTurn_normal {ob : Out C (Out.drop hc (o.cat oc)).st.H Γ₁}
    (hb : body (Out.drop hc (o.cat oc)).st = .ok (.normal ob))
    {ou : Out C (Out.drop h₁ ((Out.drop hc (o.cat oc)).cat ob)).st.H Γu}
    (h : u (Out.drop h₁ ((Out.drop hc (o.cat oc)).cat ob)).st = .ok ou) :
    loopTurn hc pre c h₁ body hu u (o, k) =
      .ok (Out.drop hu ((Out.drop h₁ ((Out.drop hc (o.cat oc)).cat ob)).cat ou), .go) := by
  simp only [loopTurn, cond_ok hp hv, ok_bind, if_true, turn_normal hb, upd_ok h]; rfl

/-- The body ends normally and the update halts. -/
theorem loopTurn_normal_error {ob : Out C (Out.drop hc (o.cat oc)).st.H Γ₁}
    (hb : body (Out.drop hc (o.cat oc)).st = .ok (.normal ob))
    (h : u (Out.drop h₁ ((Out.drop hc (o.cat oc)).cat ob)).st = .error e) :
    loopTurn hc pre c h₁ body hu u (o, k) = .error e := by
  simp only [loopTurn, cond_ok hp hv, ok_bind, if_true, turn_normal hb, upd_error h, error_bind]

/-- **The body ends by `continue`** and the update runs. -/
theorem loopTurn_cont {ob : Out C (Out.drop hc (o.cat oc)).st.H Γ}
    (hb : body (Out.drop hc (o.cat oc)).st = .ok (.jump .cont ob))
    {ou : Out C ((Out.drop hc (o.cat oc)).cat ob).st.H Γu}
    (h : u ((Out.drop hc (o.cat oc)).cat ob).st = .ok ou) :
    loopTurn hc pre c h₁ body hu u (o, k) =
      .ok (Out.drop hu (((Out.drop hc (o.cat oc)).cat ob).cat ou), .go) := by
  simp only [loopTurn, cond_ok hp hv, ok_bind, if_true, turn_cont hb, upd_ok h]; rfl

/-- The body ends by `continue` and the update halts. -/
theorem loopTurn_cont_error {ob : Out C (Out.drop hc (o.cat oc)).st.H Γ}
    (hb : body (Out.drop hc (o.cat oc)).st = .ok (.jump .cont ob))
    (h : u ((Out.drop hc (o.cat oc)).cat ob).st = .error e) :
    loopTurn hc pre c h₁ body hu u (o, k) = .error e := by
  simp only [loopTurn, cond_ok hp hv, ok_bind, if_true, turn_cont hb, upd_error h, error_bind]

/-- **The body ends by `break`**: the loop is done, the update skipped. -/
theorem loopTurn_brk {ob : Out C (Out.drop hc (o.cat oc)).st.H Γ}
    (hb : body (Out.drop hc (o.cat oc)).st = .ok (.jump .brk ob)) :
    loopTurn hc pre c h₁ body hu u (o, k) = .ok ((Out.drop hc (o.cat oc)).cat ob, .done) := by
  simp only [loopTurn, cond_ok hp hv, ok_bind, if_true, turn_brk hb]; rfl

/-- **The body ends by `return`**: the loop returns, the update skipped. -/
theorem loopTurn_ret {ob : Out C (Out.drop hc (o.cat oc)).st.H Γ}
    (hb : body (Out.drop hc (o.cat oc)).st = .ok (.jump .ret ob)) :
    loopTurn hc pre c h₁ body hu u (o, k) = .ok ((Out.drop hc (o.cat oc)).cat ob, .ret) := by
  simp only [loopTurn, cond_ok hp hv, ok_bind, if_true, turn_ret hb]; rfl

end Pre

/-! ## One turn of a `do … while` loop -/

/-- The body halts. -/
theorem doTurn_body_error (hb : body o.st = .error e) :
    doTurn h₁ body hc pre c (o, k) = .error e := by
  simp only [doTurn, turn_error hb, error_bind]

section Normal

variable {ob : Out C o.st.H Γ₁} (hb : body o.st = .ok (.normal ob))
include hb

/-- The body ends normally and the prefix halts. -/
theorem doTurn_normal_pre_error (hp : pre (Out.drop h₁ (o.cat ob)).st = .error e) :
    doTurn h₁ body hc pre c (o, k) = .error e := by
  simp only [doTurn, turn_normal hb, ok_bind, cond_pre_error hp, error_bind]

variable {oc : Out C (Out.drop h₁ (o.cat ob)).st.H Γc}
  (hp : pre (Out.drop h₁ (o.cat ob)).st = .ok oc)
include hp

/-- The body ends normally and the condition halts. -/
theorem doTurn_normal_cond_error (hv : c.evalT oc.st = .error e) :
    doTurn h₁ body hc pre c (o, k) = .error e := by
  simp only [doTurn, turn_normal hb, ok_bind, cond_val_error hp hv, error_bind]

/-- **The body ends normally and the condition is read**: the loop goes on
where it is true and is done where it is false. -/
theorem doTurn_normal {b : Bool} (hv : c.evalT oc.st = .ok b) :
    doTurn h₁ body hc pre c (o, k) =
      .ok (Out.drop hc ((Out.drop h₁ (o.cat ob)).cat oc), if b then .go else .done) := by
  simp only [doTurn, turn_normal hb, ok_bind, cond_ok hp hv]; rfl

end Normal

section Cont

variable {ob : Out C o.st.H Γ} (hb : body o.st = .ok (.jump .cont ob))
include hb

/-- The body ends by `continue` and the prefix halts. -/
theorem doTurn_cont_pre_error (hp : pre (o.cat ob).st = .error e) :
    doTurn h₁ body hc pre c (o, k) = .error e := by
  simp only [doTurn, turn_cont hb, ok_bind, cond_pre_error hp, error_bind]

variable {oc : Out C (o.cat ob).st.H Γc} (hp : pre (o.cat ob).st = .ok oc)
include hp

/-- The body ends by `continue` and the condition halts. -/
theorem doTurn_cont_cond_error (hv : c.evalT oc.st = .error e) :
    doTurn h₁ body hc pre c (o, k) = .error e := by
  simp only [doTurn, turn_cont hb, ok_bind, cond_val_error hp hv, error_bind]

/-- **The body ends by `continue` and the condition is read**: the loop goes
on where it is true and is done where it is false. -/
theorem doTurn_cont {b : Bool} (hv : c.evalT oc.st = .ok b) :
    doTurn h₁ body hc pre c (o, k) =
      .ok (Out.drop hc ((o.cat ob).cat oc), if b then .go else .done) := by
  simp only [doTurn, turn_cont hb, ok_bind, cond_ok hp hv]; rfl

end Cont

/-- **The body ends by `break`**: the loop is done, the condition skipped. -/
theorem doTurn_brk {ob : Out C o.st.H Γ} (hb : body o.st = .ok (.jump .brk ob)) :
    doTurn h₁ body hc pre c (o, k) = .ok (o.cat ob, .done) := by
  simp only [doTurn, turn_brk hb, ok_bind]; rfl

/-- **The body ends by `return`**: the loop returns, the condition skipped. -/
theorem doTurn_ret {ob : Out C o.st.H Γ} (hb : body o.st = .ok (.jump .ret ob)) :
    doTurn h₁ body hc pre c (o, k) = .ok (o.cat ob, .ret) := by
  simp only [doTurn, turn_ret hb, ok_bind]; rfl

end Parts

/-! ## The flag and the exit

`f` is any iteration map, so these serve both loops. -/

theorem goOn_true {x : Out C H Γ × Stop} : goOn x = .ok true ↔ x.2 = .go := by
  simp only [goOn, Except.ok.injEq, beq_iff_eq]

theorem goOn_false {x : Out C H Γ × Stop} : goOn x = .ok false ↔ x.2 = .done ∨ x.2 = .ret := by
  obtain ⟨_, k⟩ := x
  cases k <;> simp only [goOn, Except.ok.injEq, beq_eq_false_iff_ne, ne_eq, reduceCtorEq,
    not_true_eq_false, not_false_eq_true, or_self, or_true, true_or]

section Steps

variable {f : Out C H Γ × Stop → TRes (Out C H Γ × Stop)} {o : Out C H Γ}

/-- A step at `.go` whose turn halts is done with the halt. -/
theorem step_error {e : THalt} (h : f (o, .go) = .error e) :
    TLoop.step f goOn (o, .go) = .inr (.error e) := by
  simp only [TLoop.step, goOn_true.mpr, h]

/-- A step at `.go` leads to where its turn ends, whatever flag that has. -/
theorem step_ok {y : Out C H Γ × Stop} (h : f (o, .go) = .ok y) :
    TLoop.step f goOn (o, .go) = .inl y := by
  simp only [TLoop.step, goOn_true.mpr, h]

/-- A step at `.done` or `.ret` is done, the state unchanged. -/
theorem step_stop {k : Stop} (hk : k ≠ .go) :
    TLoop.step f goOn (o, k) = .inr (.ok (o, k)) := by
  cases k <;> first | exact absurd rfl hk | rfl

/-- **A run never ends with the flag `.go`.** -/
theorem run_ne_go (x : Out C H Γ × Stop) (o' : Out C H Γ) : TLoop.run f goOn x ≠ .ok (o', .go) := by
  refine TLoop.run_induct (P := fun _ => True)
    (Q := fun r : TRes (Out C H Γ × Stop) => r ≠ .ok (o', .go)) trivial ?_ nofun
  rintro ⟨o, k⟩ -
  cases k with
  | go =>
    cases h : f (o, .go) with
    | error => rw [step_error h]; exact nofun
    | ok => rw [step_ok h]; trivial
  | done => exact nofun
  | ret => exact nofun

end Steps

/-- A loop that is done, by a false condition or a `break`, ends normally. -/
theorem leave_done (o : Out C H Γ) : leave (.ok (o, .done)) = .ok (.normal o) := rfl

/-- A `return` is passed on. -/
theorem leave_ret (o : Out C H Γ) : leave (.ok (o, .ret)) = .ok (.jump .ret o) := rfl

/-- Every halt is passed on. -/
theorem leave_error (e : THalt) : leave (.error e : TRes (Out C H Γ × Stop)) = .error e := rfl

/-- **A loop that goes on after every number of turns diverges.** -/
theorem leave_diverge {f : Out C H Γ × Stop → TRes (Out C H Γ × Stop)} {x : Out C H Γ × Stop}
    (h : ∀ n, ∃ y, TLoop.iterN f goOn n x = .inl y) :
    leave (TLoop.run f goOn x) = .error .diverge := by
  have hex : ¬ ∃ r n, TLoop.iterN f goOn n x = .inr r := by
    rintro ⟨r, n, hr⟩
    obtain ⟨y, hy⟩ := h n
    rw [hy] at hr; cases hr
  simp only [TLoop.run, hex, dite_false]; rfl

end XRun

/-! ## The loops of the surface syntax -/

/-- `XRun.loop_eq` for the run of a surface `for`/`while`. -/
theorem XStmt.run_loop {Γ Γc Γ₁ Γu : Ctx} (a : LoopAnn C Γ) (pre : Prog C Γ Γc)
    (c : Val C Γc .bool) (body : XProg C Γ Γ₁) (u : Prog C Γ Γu) (σ : State C Γ) :
    (XStmt.loop a pre c body u).run σ =
      XRun.leave (TLoop.run
        (XRun.loopTurn pre.ext (Prog.runR pre) c body.ext body.run u.ext (Prog.runR u))
        XRun.goOn (⟨σ, List.prefix_refl _⟩, .go)) := by
  simp only [XStmt.run, XRun.loop_eq]

/-- `XRun.doWhile_eq` for the run of a surface `do … while`. -/
theorem XStmt.run_doWhile {Γ Γ₁ Γc : Ctx} (a : LoopAnn C Γ) (body : XProg C Γ Γ₁)
    (pre : Prog C Γ Γc) (c : Val C Γc .bool) (σ : State C Γ) :
    (XStmt.doWhile a body pre c).run σ =
      XRun.leave (TLoop.run (XRun.doTurn body.ext body.run pre.ext (Prog.runR pre) c)
        XRun.goOn (⟨σ, List.prefix_refl _⟩, .go)) := by
  simp only [XStmt.run, XRun.doWhile_eq]

/-! ## A checked instance

Both loops from `i = 0`, through one `continue` and one `break`. -/

namespace SourceTurnCheck

def C0 : Contract := {vars := []}
abbrev G : Ctx := [.val .uint]

/-- `i`, the only local. -/
def i : Val C0 G .uint := .simple (.local .here)

/-- `++i;` -/
def incr : Prog C0 G G := .cons (.incDec (p := .uint) .preInc rfl (.local .here)) .nil

/-- `if (i == n) continue; break;` -/
def contAt (n : Int) (hn : PrimTy.uint.inRange n = true) : XProg C0 G G :=
  .cons (.ite (.binop .eqB rfl rfl i (.simple (.lit n hn))) (.cons .cont .nil) .nil) (.cons .brk .nil)

/-- `for (; true; ++i) { if (i == 0) continue; break; }` -/
def forLoop : XStmt C0 G G := .loop .auto .nil (.simple (.bool true)) (contAt 0 rfl) incr

/-- `do { ++i; if (i == 1) continue; break; } while (true);` -/
def doLoop : XStmt C0 G G :=
  .doWhile .auto (.cons (.stmt (.incDec (p := .uint) .preInc rfl (.local .here))) (contAt 1 rfl))
    .nil (.simple (.bool true))

/-- The start, `i = 0`. -/
def start : State C0 G := (State.init C0).push (t := .val .uint) (PrimTy.dflt .uint)

/-- How a run ended: whether normally, and `i` there. -/
def seen {H : HTy} (r : TRes (XOut C0 H G G)) : TRes (Bool × Int) :=
  r.map fun
    | .normal o => (true, (TEnv.get .here o.st.env : PrimTy.uint.Denote).1)
    | .jump _ o => (false, (TEnv.get .here o.st.env : PrimTy.uint.Denote).1)

/-- The update runs after the `continue` and not after the `break`: `i = 1`. -/
theorem forLoop_runs : seen (forLoop.run start) = .ok (true, 1) := by
  rw [forLoop, XStmt.run_loop, TLoop.run_of_iterN (n := 3) rfl]; rfl

/-- After the `continue` the loop goes round again, and the `break` ends it
normally: `i = 2`. -/
theorem doLoop_runs : seen (doLoop.run start) = .ok (true, 2) := by
  rw [doLoop, XStmt.run_doWhile, TLoop.run_of_iterN (n := 3) rfl]; rfl

end SourceTurnCheck

end Solidity

/-! ## Axioms -/

/-- info: 'Solidity.XRun.loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loop_eq
/-- info: 'Solidity.XRun.doWhile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhile_eq
/-- info: 'Solidity.XRun.loopTurn_pre_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loopTurn_pre_error
/-- info: 'Solidity.XRun.loopTurn_cond_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loopTurn_cond_error
/-- info: 'Solidity.XRun.loopTurn_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loopTurn_false
/-- info: 'Solidity.XRun.loopTurn_body_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loopTurn_body_error
/-- info: 'Solidity.XRun.loopTurn_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loopTurn_normal
/-- info: 'Solidity.XRun.loopTurn_normal_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loopTurn_normal_error
/-- info: 'Solidity.XRun.loopTurn_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loopTurn_cont
/-- info: 'Solidity.XRun.loopTurn_cont_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loopTurn_cont_error
/-- info: 'Solidity.XRun.loopTurn_brk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loopTurn_brk
/-- info: 'Solidity.XRun.loopTurn_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.loopTurn_ret
/-- info: 'Solidity.XRun.doTurn_body_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doTurn_body_error
/-- info: 'Solidity.XRun.doTurn_normal_pre_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doTurn_normal_pre_error
/-- info: 'Solidity.XRun.doTurn_normal_cond_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doTurn_normal_cond_error
/-- info: 'Solidity.XRun.doTurn_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doTurn_normal
/-- info: 'Solidity.XRun.doTurn_cont_pre_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doTurn_cont_pre_error
/-- info: 'Solidity.XRun.doTurn_cont_cond_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doTurn_cont_cond_error
/-- info: 'Solidity.XRun.doTurn_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doTurn_cont
/-- info: 'Solidity.XRun.doTurn_brk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doTurn_brk
/-- info: 'Solidity.XRun.doTurn_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doTurn_ret
/-- info: 'Solidity.XRun.run_ne_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.run_ne_go
/-- info: 'Solidity.XRun.leave_diverge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.leave_diverge
/-- info: 'Solidity.XStmt.run_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XStmt.run_loop
/-- info: 'Solidity.XStmt.run_doWhile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XStmt.run_doWhile
/-- info: 'Solidity.SourceTurnCheck.forLoop_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SourceTurnCheck.forLoop_runs
/-- info: 'Solidity.SourceTurnCheck.doLoop_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SourceTurnCheck.doLoop_runs
/-- info: 'Solidity.XRun.goOn_true' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.goOn_true
/-- info: 'Solidity.XRun.goOn_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.goOn_false
/-- info: 'Solidity.XRun.step_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.step_error
/-- info: 'Solidity.XRun.step_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.step_ok
/-- info: 'Solidity.XRun.step_stop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.step_stop
/-- info: 'Solidity.XRun.leave_done' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.leave_done
/-- info: 'Solidity.XRun.leave_ret' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.leave_ret
/-- info: 'Solidity.XRun.leave_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XRun.leave_error
