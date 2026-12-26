import Solidity.Semantics.Surface.LowerCorrect.DoWhileSource
import Solidity.Semantics.Surface.LowerCorrect.Jumps
import Solidity.Semantics.Surface.LowerCorrect.SourceTurn

/-!
# Unrolling the source loops

A source loop from any state is its first turn, then the same loop from the
state that turn reached, the heap growth composed (`after`, over `Out.cat`).
All names are in `Solidity.XRun.Unroll`; nothing here is about the lowering.

* `for`/`while`: `loop_unroll`; a first turn that halts ends the loop
  (`loop_error`), as do a false condition, a `break` and a `return`
  (`loop_false`, `loop_brk`, `loop_ret`); else the loop follows (`loop_go`).
  Which turns halt or go on is `XRun.loopTurn_*` (`LowerCorrect/SourceTurn.lean`).
* `do … while`: `doWhile_unroll`; `doWhile_false`, `doWhile_go`.  A halt, a
  `break` and a `return` are `XRun.doWhile_error`, `XRun.doWhile_brk` and
  `XRun.doWhile_ret` (`LowerCorrect/DoWhileSource.lean`).
* The statements: `run_loop_unroll`, `run_doWhile_unroll`.
* `do body while (c)` is `{ body } for (; c; ) body` when the body cannot jump
  (`run_doWhile_eq_blockLoop_of_noJump`).  `NoJump` says what that means: from
  no state does the body's run end by a `break`, a `continue` or a `return`;
  an intrinsic body is one (`NoJump.surface`).  A `return` does no harm: it is
  enough that no run ends by `break` or `continue` (`XRun.NoStray`), for the
  steps (`doWhile_eq_block_loop`) and the statements
  (`run_doWhile_eq_blockLoop`).  Those two do break the law
  (`cont_breaks_law`, `brk_breaks_law`).
-/

namespace Solidity.XRun.Unroll

variable {C : Contract} {Γ Γc Γ₁ Γu : Ctx} {H : HTy}

/-! ## A run carried on from a state reached -/

/-- What a statement does from `o.st`, as a run from where `o` started: the
heap growths composed, the way it ends kept. -/
def after {Γ' : Ctx} (o : Out C H Γ) (r : TRes (XOut C o.st.H Γ Γ')) : TRes (XOut C H Γ Γ') :=
  r.map fun
    | .normal o' => .normal (o.cat o')
    | .jump j o' => .jump j (o.cat o')

/-- A loop after its first turn `t`: `L` again from the state reached if the
turn goes on, else the loop's end. -/
def again (L : XStep C Γ Γ) (t : TRes (Out C H Γ × Stop)) : TRes (XOut C H Γ Γ) :=
  match t with
  | .error e => .error e
  | .ok (o, .go) => after o (L o.st)
  | .ok (o, .done) => .ok (.normal o)
  | .ok (o, .ret) => .ok (.jump .ret o)

/-- A loop state reached from `o.st`, as one reached through `o`. -/
def lift (o : Out C H Γ) (x : Out C o.st.H Γ × Stop) : Out C H Γ × Stop := (o.cat x.1, x.2)

theorem leave_lift (o : Out C H Γ) (r : TRes (Out C o.st.H Γ × Stop)) :
    leave (r.map (lift o)) = after o (leave r) := by
  rcases r with _ | ⟨_, _ | _ | _⟩ <;> rfl

section Lift

variable (hc : Ext Γ Γc) (pre : TStep C Γ Γc) (c : Val C Γc .bool) (h₁ : Ext Γ Γ₁)
  (body : XStep C Γ Γ₁) (hu : Ext Γ Γu) (u : TStep C Γ Γu) (o : Out C H Γ)

theorem cond_lift (a : Out C o.st.H Γ) :
    cond hc pre c (o.cat a) = (cond hc pre c a).map fun r => (o.cat r.1, r.2) := by
  simp only [cond, Out.cat]
  cases pre a.st with
  | error => rfl
  | ok oc => simp only [bind, Except.bind]; cases c.evalT oc.st <;> rfl

theorem turn_lift (a : Out C o.st.H Γ) :
    turn h₁ body (o.cat a) = (turn h₁ body a).map (lift o) := by
  simp only [turn, Out.cat]
  rcases body a.st with _ | _ | ⟨_ | _ | _, _⟩ <;> rfl

theorem upd_lift (a : Out C o.st.H Γ) : upd hu u (o.cat a) = (upd hu u a).map o.cat := by
  simp only [upd, Out.cat]
  cases u a.st <;> rfl

theorem loopTurn_lift (x : Out C o.st.H Γ × Stop) :
    loopTurn hc pre c h₁ body hu u (lift o x) =
      (loopTurn hc pre c h₁ body hu u x).map (lift o) := by
  simp only [loopTurn, lift, cond_lift]
  rcases cond hc pre c x.1 with _ | ⟨a, _ | _⟩
  · rfl
  · rfl
  · simp only [Except.map, bind, Except.bind, if_true, turn_lift]
    rcases turn h₁ body a with _ | ⟨b, _ | _ | _⟩
    · rfl
    · simp only [Except.map, lift, upd_lift]
      cases upd hu u b <;> rfl
    · rfl
    · rfl

theorem doWhileTurn_lift (x : Out C o.st.H Γ × Stop) :
    doWhileTurn h₁ body hc pre c (lift o x) =
      (doWhileTurn h₁ body hc pre c x).map (lift o) := by
  simp only [doWhileTurn, lift, turn_lift]
  rcases turn h₁ body x.1 with _ | ⟨a, _ | _ | _⟩
  · rfl
  · simp only [Except.map, bind, Except.bind, lift, cond_lift]
    cases cond hc pre c a <;> rfl
  · rfl
  · rfl

/-- The `for` loop from a state reached through `o` is the loop from that
state, `o` carried. -/
theorem loop_after :
    leave (TLoop.run (loopTurn hc pre c h₁ body hu u) goOn (o, .go)) =
      after o (loop hc pre c h₁ body hu u o.st) := by
  rw [loop_eq, ← leave_lift]
  exact congrArg leave (TLoop.run_map (lift o) (fun _ => rfl)
    (loopTurn_lift hc pre c h₁ body hu u o) (⟨o.st, List.prefix_refl _⟩, .go))

/-- The `do … while` loop from a state reached through `o` is the loop from
that state, `o` carried. -/
theorem doWhile_after :
    leave (doWhileRun h₁ body hc pre c (o, .go)) = after o (doWhile h₁ body hc pre c o.st) := by
  rw [doWhile_eq_leave, ← leave_lift]
  exact congrArg leave (TLoop.run_map (lift o) (fun _ => rfl)
    (doWhileTurn_lift hc pre c h₁ body o) (⟨o.st, List.prefix_refl _⟩, .go))

end Lift

/-! ## `for` and `while` -/

section Loop

variable {hc : Ext Γ Γc} {pre : TStep C Γ Γc} {c : Val C Γc .bool} {h₁ : Ext Γ Γ₁}
  {body : XStep C Γ Γ₁} {hu : Ext Γ Γu} {u : TStep C Γ Γu}

/-- **A `for` loop is its first turn, then the same loop from the state
reached.** -/
theorem loop_unroll (σ : State C Γ) :
    loop hc pre c h₁ body hu u σ =
      again (loop hc pre c h₁ body hu u)
        (loopTurn hc pre c h₁ body hu u (⟨σ, List.prefix_refl _⟩, .go)) := by
  rw [loop_eq, TLoop.run_unfold]
  rcases h : loopTurn hc pre c h₁ body hu u (⟨σ, List.prefix_refl _⟩, .go) with _ | ⟨o, k⟩
  · rw [step_error h]; rfl
  · rw [step_ok h]
    cases k with
    | go => exact loop_after hc pre c h₁ body hu u o
    | done => simp only [TLoop.run_unfold, step_stop (k := .done) nofun]; rfl
    | ret => simp only [TLoop.run_unfold, step_stop (k := .ret) nofun]; rfl

variable {σ : State C Γ}

/-- **The first turn halts: so does the loop**, for each of the five halts
`loopTurn_pre_error`, `loopTurn_cond_error`, `loopTurn_body_error`,
`loopTurn_normal_error` and `loopTurn_cont_error`. -/
theorem loop_error {e : THalt}
    (h : loopTurn hc pre c h₁ body hu u (⟨σ, List.prefix_refl _⟩, .go) = .error e) :
    loop hc pre c h₁ body hu u σ = .error e := by
  rw [loop_unroll, h]; rfl

/-- **The first turn goes on: the loop follows**, whether the body ended
normally (`loopTurn_normal`) or by `continue` (`loopTurn_cont`). -/
theorem loop_go {o : Out C σ.H Γ}
    (h : loopTurn hc pre c h₁ body hu u (⟨σ, List.prefix_refl _⟩, .go) = .ok (o, .go)) :
    loop hc pre c h₁ body hu u σ = after o (loop hc pre c h₁ body hu u o.st) := by
  rw [loop_unroll, h]; rfl

variable {oc : Out C σ.H Γc} (hp : pre σ = .ok oc)
include hp

/-- **The condition is false**: the loop ends normally, the prefix's locals popped. -/
theorem loop_false (hv : c.evalT oc.st = .ok false) :
    loop hc pre c h₁ body hu u σ = .ok (.normal (Out.drop hc oc)) := by
  rw [loop_unroll, loopTurn_false hp hv]; rfl

variable (hv : c.evalT oc.st = .ok true) {ob : Out C (Out.drop hc oc).st.H Γ}
include hv

/-- **The body ends by `break`**: the loop ends normally there. -/
theorem loop_brk (hb : body (Out.drop hc oc).st = .ok (.jump .brk ob)) :
    loop hc pre c h₁ body hu u σ = .ok (.normal ((Out.drop hc oc).cat ob)) := by
  rw [loop_unroll, loopTurn_brk hp hv hb]; rfl

/-- **The body ends by `return`**: so does the loop. -/
theorem loop_ret (hb : body (Out.drop hc oc).st = .ok (.jump .ret ob)) :
    loop hc pre c h₁ body hu u σ = .ok (.jump .ret ((Out.drop hc oc).cat ob)) := by
  rw [loop_unroll, loopTurn_ret hp hv hb]; rfl

end Loop

/-! ## `do … while` -/

section DoWhile

variable {h₁ : Ext Γ Γ₁} {body : XStep C Γ Γ₁} {hc : Ext Γ Γc} {pre : TStep C Γ Γc}
  {c : Val C Γc .bool}

/-- **A `do … while` loop is its first turn, then the same loop from the state
reached.** -/
theorem doWhile_unroll (σ : State C Γ) :
    doWhile h₁ body hc pre c σ =
      again (doWhile h₁ body hc pre c)
        (doWhileTurn h₁ body hc pre c (⟨σ, List.prefix_refl _⟩, .go)) := by
  rw [doWhile_first]
  rcases doWhileTurn h₁ body hc pre c (⟨σ, List.prefix_refl _⟩, .go) with _ | ⟨o, _ | _ | _⟩
  · rfl
  · exact doWhile_after hc pre c h₁ body o
  · exact congrArg leave (doWhileRun_stop (k := .done) nofun)
  · exact congrArg leave (doWhileRun_stop (k := .ret) nofun)

/-- **The first turn goes on, the condition true (`doWhileTurn_true`): the loop
follows.** -/
theorem doWhile_go {σ : State C Γ} {o : Out C σ.H Γ}
    (h : doWhileTurn h₁ body hc pre c (⟨σ, List.prefix_refl _⟩, .go) = .ok (o, .go)) :
    doWhile h₁ body hc pre c σ = after o (doWhile h₁ body hc pre c o.st) := by
  rw [doWhile_unroll, h]; rfl

/-- **The condition is false**: the loop ends normally, the prefix's locals popped. -/
theorem doWhile_false {σ : State C Γ} {o : Out C σ.H Γ}
    (h : DoWhileReaches h₁ body ⟨σ, List.prefix_refl _⟩ o) {oc : Out C o.st.H Γc}
    (hp : pre o.st = .ok oc) (hv : c.evalT oc.st = .ok false) :
    doWhile h₁ body hc pre c σ = .ok (.normal (Out.drop hc (o.cat oc))) :=
  doWhile_stop (doWhileTurn_false h hp hv rfl) nofun

end DoWhile

/-! ## `do … while` as its body, then a `for` loop -/

/-- **The body cannot jump**: from no state does its run end by a `break`, a
`continue` or a `return`, a `return` inside an inner loop included.  It may
halt, and an inner loop may catch its own `break` and `continue`. -/
def NoJump (body : XStep C Γ Γ₁) : Prop :=
  ∀ (σ : State C Γ) (j : Jump) (o : Out C σ.H Γ), body σ ≠ .ok (.jump j o)

theorem NoJump.noStray {body : XStep C Γ Γ₁} (hb : NoJump body) (σ : State C Γ) :
    NoStray (body σ) := fun j o h => absurd h (hb σ j o)

/-- An intrinsic sequence cannot jump. -/
theorem NoJump.surface (P : Prog C Γ Γ₁) : NoJump P.surface.run := by
  intro σ j o h
  rw [Prog.surface_run] at h
  cases hP : P.run σ <;> rw [hP] at h <;> cases h

/-- The empty update. -/
abbrev skip : TStep C Γ Γ := Prog.runR .nil

section Law

variable (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hc : Ext Γ Γc) (pre : TStep C Γ Γc)
  (c : Val C Γc .bool)

/-- A turn of the `for` loop with the empty update: the condition, the body. -/
theorem loopTurn_skip (x : Out C H Γ × Stop) :
    loopTurn hc pre c h₁ body .refl skip x =
      cond hc pre c x.1 >>= fun r => if r.2 then turn h₁ body r.1 else .ok (r.1, .done) := by
  simp only [loopTurn]
  rcases cond hc pre c x.1 with _ | ⟨a, _ | _⟩
  · rfl
  · rfl
  · simp only [bind, Except.bind, if_true]
    rcases turn h₁ body a with _ | ⟨_, _ | _ | _⟩ <;> rfl

/-- The `for` loop with the empty update, from any loop state. -/
noncomputable def forRun : Out C H Γ × Stop → TRes (Out C H Γ × Stop) :=
  TLoop.run (loopTurn hc pre c h₁ body .refl skip) goOn

/-- What `do … while` does once its body has gone on: the condition, then the
loop again. -/
noncomputable def rest (o : Out C H Γ) : TRes (Out C H Γ × Stop) :=
  cond hc pre c o >>= fun r => doWhileRun h₁ body hc pre c (r.1, if r.2 then .go else .done)

variable {h₁ body hc pre c}

theorem forRun_stop {o : Out C H Γ} {k : Stop} (hk : k ≠ .go) :
    forRun h₁ body hc pre c (o, k) = .ok (o, k) := by
  rw [forRun, TLoop.run_unfold, step_stop hk]

theorem forRun_go (o : Out C H Γ) :
    forRun h₁ body hc pre c (o, .go) =
      loopTurn hc pre c h₁ body .refl skip (o, .go) >>= forRun h₁ body hc pre c := by
  rw [forRun, TLoop.run_unfold]
  cases h : loopTurn hc pre c h₁ body .refl skip (o, .go) with
  | error => rw [step_error h]; rfl
  | ok => rw [step_ok h]; rfl

theorem doWhileRun_rest (o : Out C H Γ) :
    doWhileRun h₁ body hc pre c (o, .go) =
      turn h₁ body o >>= fun y => match y.2 with
        | .go => rest h₁ body hc pre c y.1
        | k => .ok (y.1, k) := by
  rw [doWhileRun_go, doWhileTurn]
  rcases turn h₁ body o with _ | ⟨a, _ | _ | _⟩
  · rfl
  · simp only [rest, bind, Except.bind]
    cases cond hc pre c a <;> rfl
  · exact doWhileRun_stop (k := .done) nofun
  · exact doWhileRun_stop (k := .ret) nofun

/-- Where `do … while` ends, the `for` loop from after its body ends alike. -/
theorem forRun_of_doWhile (n : Nat) {o : Out C H Γ} {r : TRes (Out C H Γ × Stop)}
    (h : TLoop.iterN (doWhileTurn h₁ body hc pre c) doWhileGoes n (o, .go) = .inr r) :
    turn h₁ body o >>= forRun h₁ body hc pre c = r := by
  induction n generalizing o with
  | zero => cases h
  | succ n ih =>
    have hr : doWhileRun h₁ body hc pre c (o, .go) = r := TLoop.run_of_iterN h
    rw [doWhileRun_rest] at hr
    simp only [TLoop.iterN, TLoop.step, show doWhileGoes (o, Stop.go) = .ok true from rfl,
      doWhileTurn] at h
    revert hr; revert h
    rcases turn h₁ body o with _ | ⟨a, _ | _ | _⟩ <;> intro h hr
    · exact hr
    · show forRun h₁ body hc pre c (a, .go) = r
      replace hr : rest h₁ body hc pre c a = r := hr
      rw [forRun_go, loopTurn_skip]
      simp only [rest] at hr
      simp only [bind, Except.bind] at h hr ⊢
      revert hr; revert h
      rcases cond hc pre c a with _ | ⟨b, _ | _⟩ <;> intro h hr
      · exact hr
      · exact (forRun_stop (k := .done) nofun).trans
          ((doWhileRun_stop (k := .done) nofun).symm.trans hr)
      · exact ih h
    · exact (forRun_stop (k := .done) nofun).trans hr
    · exact (forRun_stop (k := .ret) nofun).trans hr

/-- Where the `for` loop ends, `do … while` past its body ends alike. -/
theorem rest_of_forRun (n : Nat) {o : Out C H Γ} {r : TRes (Out C H Γ × Stop)}
    (h : TLoop.iterN (loopTurn hc pre c h₁ body .refl skip) goOn n (o, .go) = .inr r) :
    rest h₁ body hc pre c o = r := by
  induction n generalizing o with
  | zero => cases h
  | succ n ih =>
    have hr : forRun h₁ body hc pre c (o, .go) = r := TLoop.run_of_iterN h
    rw [forRun_go, loopTurn_skip] at hr
    simp only [TLoop.iterN, TLoop.step, show goOn (o, Stop.go) = .ok true from rfl,
      loopTurn_skip] at h
    simp only [rest]
    simp only [bind, Except.bind] at h hr ⊢
    revert hr; revert h
    rcases cond hc pre c o with _ | ⟨a, _ | _⟩ <;> intro h hr
    · exact hr
    · exact (doWhileRun_stop (k := .done) nofun).trans
        ((forRun_stop (k := .done) nofun).symm.trans hr)
    · show doWhileRun h₁ body hc pre c (a, .go) = r
      rw [doWhileRun_rest]
      simp only [if_true] at h hr
      revert hr; revert h
      rcases turn h₁ body a with _ | ⟨b, _ | _ | _⟩ <;> intro h hr
      · exact hr
      · exact ih h
      · exact (forRun_stop (k := .done) nofun).symm.trans hr
      · exact (forRun_stop (k := .ret) nofun).symm.trans hr

/-- **For every body**, jumps included: `do … while` is one run of the body as
a turn, then the `for` loop with the empty update. -/
theorem doWhileRun_eq_forRun (o : Out C H Γ) :
    doWhileRun h₁ body hc pre c (o, .go) = turn h₁ body o >>= forRun h₁ body hc pre c := by
  by_cases hd : ∃ r n, TLoop.iterN (doWhileTurn h₁ body hc pre c) doWhileGoes n (o, .go) = .inr r
  · obtain ⟨r, n, h⟩ := hd
    exact (TLoop.run_of_iterN h).trans (forRun_of_doWhile n h).symm
  · have hdiv : doWhileRun h₁ body hc pre c (o, .go) = .error .diverge := by
      simp only [doWhileRun, TLoop.run, hd, dite_false]
    have hrest := doWhileRun_rest (h₁ := h₁) (body := body) (hc := hc) (pre := pre) (c := c) o
    revert hrest
    rcases turn h₁ body o with _ | ⟨a, _ | _ | _⟩ <;> intro hrest
    · exact hrest
    · refine hrest.trans ?_
      show rest h₁ body hc pre c a = forRun h₁ body hc pre c (a, .go)
      by_cases hf : ∃ r n,
          TLoop.iterN (loopTurn hc pre c h₁ body .refl skip) goOn n (a, .go) = .inr r
      · obtain ⟨r, n, h⟩ := hf
        exact (rest_of_forRun n h).trans (TLoop.run_of_iterN h).symm
      · refine (hrest.symm.trans hdiv).trans ?_
        simp only [forRun, TLoop.run, hf, dite_false]
    · exact hrest.trans (forRun_stop (k := .done) nofun).symm
    · exact hrest.trans (forRun_stop (k := .ret) nofun).symm

/-- **`do body while (c)` is `{ body } for (; c; ) body`** for a body whose run
never ends by `break` or `continue`, as `XProg.lower_noStray` says of one that
lowers outside every loop; it may `return`. -/
theorem doWhile_eq_block_loop (hb : ∀ τ, NoStray (body τ)) (σ : State C Γ) :
    doWhile h₁ body hc pre c σ =
      seq .refl (block h₁ body) (loop hc pre c h₁ body .refl skip) σ := by
  have hw : doWhile h₁ body hc pre c σ =
      leave (turn h₁ body ⟨σ, List.prefix_refl _⟩ >>= forRun h₁ body hc pre c) :=
    (doWhile_eq_leave σ).trans (congrArg leave (doWhileRun_eq_forRun _))
  rw [hw]
  simp only [seq, block]
  rcases h : body σ with e | ob | ⟨j, ob⟩
  · rw [turn_error (o := ⟨σ, List.prefix_refl _⟩) h]; rfl
  · rw [turn_normal (o := ⟨σ, List.prefix_refl _⟩) h]
    refine (loop_after hc pre c h₁ body .refl skip (Out.drop h₁ ob)).trans ?_
    simp only [scope, Except.map]
    rcases loop hc pre c h₁ body .refl skip (Out.drop h₁ ob).st with _ | _ | _ <;> rfl
  · obtain rfl := hb σ j ob h
    rw [turn_ret (o := ⟨σ, List.prefix_refl _⟩) h]
    exact congrArg leave (forRun_stop (k := .ret) nofun)

end Law

/-! ## The loops of the surface syntax -/

section Syntax

variable (a : LoopAnn C Γ) (pre : Prog C Γ Γc) (c : Val C Γc .bool) (body : XProg C Γ Γ₁)

/-- `loop_unroll` for the run of a surface `for`/`while`. -/
theorem run_loop_unroll (u : Prog C Γ Γu) (σ : State C Γ) :
    (XStmt.loop a pre c body u).run σ =
      again (XStmt.loop a pre c body u).run
        (loopTurn pre.ext (Prog.runR pre) c body.ext body.run u.ext (Prog.runR u)
          (⟨σ, List.prefix_refl _⟩, .go)) := by
  simp only [XStmt.run]; exact loop_unroll σ

/-- `doWhile_unroll` for the run of a surface `do … while`. -/
theorem run_doWhile_unroll (σ : State C Γ) :
    (XStmt.doWhile a body pre c).run σ =
      again (XStmt.doWhile a body pre c).run
        (doWhileTurn body.ext body.run pre.ext (Prog.runR pre) c
          (⟨σ, List.prefix_refl _⟩, .go)) := by
  simp only [XStmt.run]; exact doWhile_unroll σ

/-- A statement that keeps its locals, followed by the empty sequence, runs as
itself. -/
theorem seq_nil (L : XStep C Γ Γ) : seq .refl L (XProg.run .nil) = L := by
  funext σ
  simp only [seq, XProg.run]
  rcases L σ with _ | _ | _ <;> rfl

/-- `{ body } for (; c; ) body` as a surface sequence. -/
def blockLoop (a : LoopAnn C Γ) (pre : Prog C Γ Γc) (c : Val C Γc .bool)
    (body : XProg C Γ Γ₁) : XProg C Γ Γ :=
  .cons (.block body) (.cons (.loop a pre c body .nil) .nil)

/-- **A `do … while` whose body never ends by `break` or `continue` runs as its
body in a scope, then the `for` loop with the same condition and the empty
update**; the annotations do not matter. -/
theorem run_doWhile_eq_blockLoop (a' : LoopAnn C Γ) (hb : ∀ τ, NoStray (body.run τ))
    (σ : State C Γ) :
    (XStmt.doWhile a body pre c).run σ = (blockLoop a' pre c body).run σ := by
  simp only [blockLoop, XProg.run, XStmt.run, XStmt.ext]
  exact (doWhile_eq_block_loop hb σ).trans
    (congrFun (congrArg (seq .refl (block body.ext body.run)) (seq_nil _).symm) σ)

/-- **The same for a body that cannot jump.** -/
theorem run_doWhile_eq_blockLoop_of_noJump (a' : LoopAnn C Γ) (hb : NoJump body.run)
    (σ : State C Γ) :
    (XStmt.doWhile a body pre c).run σ = (blockLoop a' pre c body).run σ :=
  run_doWhile_eq_blockLoop a pre c body a' hb.noStray σ

/-- **`continue` breaks the law**: `do { continue; } while (false)` ends
normally, `{ continue; } …` ends by the `continue`. -/
theorem cont_breaks_law (a' : LoopAnn C Γ) (σ : State C Γ) :
    (XStmt.doWhile a (.cons .cont .nil) .nil (.simple (.bool false))).run σ ≠
      (blockLoop a' .nil (.simple (.bool false)) (.cons .cont .nil)).run σ := by
  simp only [XStmt.run]
  rw [doWhile_false (.cont (o := ⟨σ, List.prefix_refl _⟩) rfl)
    (oc := ⟨σ, List.prefix_refl _⟩) rfl rfl]
  exact nofun

/-- **`break` breaks the law**: `do { break; } while (c)` ends normally,
`{ break; } …` ends by the `break`. -/
theorem brk_breaks_law (a' : LoopAnn C Γ) (σ : State C Γ) :
    (XStmt.doWhile a (.cons .brk .nil) pre c).run σ ≠
      (blockLoop a' pre c (.cons .brk .nil)).run σ := by
  simp only [XStmt.run]
  rw [doWhile_brk (o := ⟨σ, List.prefix_refl _⟩) rfl]
  exact nofun

end Syntax

end Solidity.XRun.Unroll

/-! ## Axioms

The step-level laws are used by the pinned ones. -/

/-- info: 'Solidity.XRun.Unroll.loop_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.loop_error
/-- info: 'Solidity.XRun.Unroll.loop_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.loop_go
/-- info: 'Solidity.XRun.Unroll.loop_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.loop_false
/-- info: 'Solidity.XRun.Unroll.loop_brk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.loop_brk
/-- info: 'Solidity.XRun.Unroll.loop_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.loop_ret
/-- info: 'Solidity.XRun.Unroll.doWhile_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.doWhile_go
/-- info: 'Solidity.XRun.Unroll.doWhile_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.doWhile_false
/-- info: 'Solidity.XRun.Unroll.NoJump.surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.NoJump.surface
/-- info: 'Solidity.XRun.Unroll.run_loop_unroll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.run_loop_unroll
/-- info: 'Solidity.XRun.Unroll.run_doWhile_unroll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.run_doWhile_unroll
/-- info: 'Solidity.XRun.Unroll.run_doWhile_eq_blockLoop_of_noJump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.run_doWhile_eq_blockLoop_of_noJump
/-- info: 'Solidity.XRun.Unroll.cont_breaks_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.cont_breaks_law
/-- info: 'Solidity.XRun.Unroll.brk_breaks_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.Unroll.brk_breaks_law
