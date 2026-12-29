import Solidity.Semantics.Surface.Run
import Solidity.Semantics.Termination

/-!
# Invariant rules for surface loops

Rules for the runs `XRun.loop` and `XRun.doWhile` themselves, whatever steps
their condition prefix, body and update are.  The assertions are on states:

* `I` holds where a turn starts, `K` where the body ends or `continue`s: before
  the update of a `for`, before the condition of a `do … while`.  `B` holds
  after a true condition of a `for`.
* `Q` is shown at a false condition and at a `break`, the two normal ends of
  the loop; `R` at a `return` (`BodyPost`, `LoopPost`).

What a rule claims about a run that does not succeed is its set of halts `E`
(`Post`): a part of a turn that halts, run from a state in its assertion, has
to halt in `E`, and a loop that halts then halts in `E`.

* `loop_invariant`, `doWhile_invariant`: `E` contains `diverge`, since an
  invariant says nothing on the number of turns.
* `loop_measure`, `doWhile_measure`: a well-founded measure decreases on every
  turn that goes on, and `E` is any set.  If `diverge` is not in `E` the loop
  does not diverge.
* `loop_partial`, `doWhile_partial` (`E` is every halt): a run that succeeds
  ends in the postcondition; of a run that fails (a revert, a panic,
  exhaustion) or diverges nothing is claimed.
* `loop_total`, `doWhile_total` (`E` is empty): no part of a turn from the
  assertions halts, exhaustion included, and the loop succeeds in the
  postcondition.

The rules are not about the lowered loops.
-/

namespace Solidity.SurfaceLoop

variable {C : Contract} {Γ : Ctx} {α β : Type}

/-! ## Postconditions -/

/-- `r` succeeds in `P` or halts in `E`.  (`Modality.wp` of the calculus, which
this layer does not import, has only the cases `E` every halt and `E` none.) -/
def Post (E : THalt → Prop) (r : TRes α) (P : α → Prop) : Prop :=
  match r with
  | .ok a => P a
  | .error e => E e

theorem Post.bind {E : THalt → Prop} {r : TRes α} {f : α → TRes β} {P : α → Prop}
    {P' : β → Prop} (h : Post E r P) (hf : ∀ a, P a → Post E (f a) P') :
    Post E (r >>= f) P' := by
  cases r with
  | ok a => exact hf a h
  | error e => exact h

theorem Post.map {E : THalt → Prop} {r : TRes α} {f : α → β} {P : α → Prop} {P' : β → Prop}
    (h : Post E r P) (hf : ∀ a, P a → P' (f a)) : Post E (r.map f) P' := by
  cases r with
  | ok a => exact hf a h
  | error e => exact h

/-- With every halt allowed, `Post` is about the successful runs alone. -/
theorem Post.of_ok {r : TRes α} {P : α → Prop} (h : Post (fun _ => True) r P) {a : α}
    (hr : r = .ok a) : P a := by
  subst hr; exact h

/-- With no halt allowed, `Post` is success. -/
theorem Post.total {r : TRes α} {P : α → Prop} (h : Post (fun _ => False) r P) :
    ∃ a, r = .ok a ∧ P a := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => exact h.elim

/-- How a body may end: normally (its locals popped) or by `continue` in `K`,
by `break` in `Q`, by `return` in `R`. -/
def BodyPost {H : HTy} {Γ₁ : Ctx} (h₁ : Ext Γ Γ₁) (K Q R : State C Γ → Prop) :
    XOut C H Γ Γ₁ → Prop
  | .normal o => K (o.st.drop h₁)
  | .jump .cont o => K o.st
  | .jump .brk o => Q o.st
  | .jump .ret o => R o.st

/-- How a loop may end: normally in `Q`, by `return` in `R`, never by `break`
or `continue`. -/
def LoopPost {H : HTy} (Q R : State C Γ → Prop) : XOut C H Γ Γ → Prop
  | .normal o => Q o.st
  | .jump .ret o => R o.st
  | .jump _ _ => False

/-- The condition's prefix and value from `τ`: in `T` if true, in `F` if false,
the prefix's locals popped. -/
def CondPost (E : THalt → Prop) {Γc : Ctx} (hc : Ext Γ Γc) (pre : TStep C Γ Γc)
    (c : Val C Γc .bool) (T F : State C Γ → Prop) (τ : State C Γ) : Prop :=
  Post E (pre τ) fun oc => Post E (c.evalT oc.st) fun v =>
    if boolT v then T (oc.st.drop hc) else F (oc.st.drop hc)

/-! ## One turn -/

/-- Where a turn leaves the loop: going on in `I`, ended in `Q`, returned in `R`. -/
def TurnPost {H : HTy} (I Q R : State C Γ → Prop) (x : Out C H Γ × Stop) : Prop :=
  match x.2 with
  | .go => I x.1.st
  | .done => Q x.1.st
  | .ret => R x.1.st

theorem cond_post {E : THalt → Prop} {H : HTy} {Γc : Ctx} {hc : Ext Γ Γc} {pre : TStep C Γ Γc}
    {c : Val C Γc .bool} {T F : State C Γ → Prop} {o : Out C H Γ}
    (h : CondPost E hc pre c T F o.st) :
    Post E (XRun.cond hc pre c o) fun x => if x.2 then T x.1.st else F x.1.st :=
  Post.bind h fun _ hoc => Post.bind hoc fun _ hv => hv

theorem turn_post {E : THalt → Prop} {H : HTy} {Γ₁ : Ctx} {h₁ : Ext Γ Γ₁} {body : XStep C Γ Γ₁}
    {K Q R : State C Γ → Prop} {o : Out C H Γ} (h : Post E (body o.st) (BodyPost h₁ K Q R)) :
    Post E (XRun.turn h₁ body o) (TurnPost K Q R) :=
  Post.map h fun a ha => match a, ha with
    | .normal _, ha => ha
    | .jump .cont _, ha => ha
    | .jump .brk _, ha => ha
    | .jump .ret _, ha => ha

/-! ## A loop with a stop flag -/

section Flag

variable {H : HTy} {E : THalt → Prop} {F : Out C H Γ × Stop → TRes (Out C H Γ × Stop)}
  {I Q R : State C Γ → Prop}

theorem leave_post {r : TRes (Out C H Γ × Stop)}
    (h : Post E r fun x => x.2 ≠ .go ∧ TurnPost I Q R x) :
    Post E (XRun.leave r) (LoopPost Q R) :=
  Post.map h fun a ha => match a, ha with
    | (_, .go), ha => (ha.1 rfl).elim
    | (_, .done), ha => ha.2
    | (_, .ret), ha => ha.2

/-- What a step of the flag loop does from a state in `TurnPost I Q R`. -/
theorem flag_step {rel : State C Γ → State C Γ → Prop}
    (turn : ∀ o, I o.st → Post E (F (o, .go)) (TurnPost (fun τ => I τ ∧ rel τ o.st) Q R))
    (x : Out C H Γ × Stop) (hx : TurnPost I Q R x) :
    match TLoop.step F (fun x => .ok (x.2 == .go)) x with
    | .inl y => TurnPost I Q R y ∧ x.2 = .go ∧ (y.2 = .go → rel y.1.st x.1.st)
    | .inr r => Post E r fun x => x.2 ≠ .go ∧ TurnPost I Q R x := by
  obtain ⟨o, k⟩ := x
  cases k with
  | done => exact ⟨nofun, hx⟩
  | ret => exact ⟨nofun, hx⟩
  | go =>
    have h := turn o hx
    cases hF : F (o, .go) with
    | error e =>
      rw [hF] at h
      simp only [TLoop.step, beq_self_eq_true, hF]
      exact h
    | ok y =>
      rw [hF] at h
      simp only [TLoop.step, beq_self_eq_true, hF]
      obtain ⟨o', k'⟩ := y
      cases k' with
      | go => exact ⟨h.1, trivial, fun _ => h.2⟩
      | done => exact ⟨h, trivial, nofun⟩
      | ret => exact ⟨h, trivial, nofun⟩

theorem flag_invariant (hdiv : E .diverge)
    (turn : ∀ o, I o.st → Post E (F (o, .go)) (TurnPost I Q R)) {o : Out C H Γ} (hI : I o.st) :
    Post E (XRun.leave (TLoop.run F (fun x => .ok (x.2 == .go)) (o, .go))) (LoopPost Q R) := by
  refine leave_post (I := I) (TLoop.run_induct (P := TurnPost I Q R)
    (Q := fun r => Post E r fun x => x.2 ≠ .go ∧ TurnPost I Q R x) hI (fun x hx => ?_) hdiv)
  have h := flag_step (rel := fun _ _ => True)
    (by simpa only [and_true] using turn) x hx
  revert h
  cases TLoop.step F _ x with
  | inl y => exact fun h => h.1
  | inr r => exact fun h => h

/-- The rank of a stopped loop is `none`, below every `some`. -/
def flagRank (rank : State C Γ → β) (x : Out C H Γ × Stop) : Option β :=
  if x.2 = .go then some (rank x.1.st) else none

theorem flag_measure {rel : β → β → Prop} (wf : WellFounded rel) (rank : State C Γ → β)
    (turn : ∀ o, I o.st →
      Post E (F (o, .go)) (TurnPost (fun τ => I τ ∧ rel (rank τ) (rank o.st)) Q R))
    {o : Out C H Γ} (hI : I o.st) :
    Post E (XRun.leave (TLoop.run F (fun x => .ok (x.2 == .go)) (o, .go))) (LoopPost Q R) := by
  have step := flag_step (rel := fun τ' τ => rel (rank τ') (rank τ)) turn
  refine leave_post (I := I) (TLoop.run_wellFounded (I := TurnPost I Q R)
    (Q := fun r => Post E r fun x => x.2 ≠ .go ∧ TurnPost I Q R x)
    (Option.wellFounded_lt wf) (flagRank rank) (fun x y hx he => ?_) (fun x y hx he => ?_)
    (fun x r hx he => ?_) hI)
  · have h := step x hx
    rw [he] at h
    exact h.1
  · have h := step x hx
    rw [he] at h
    simp only [flagRank, h.2.1, if_true]
    split
    · exact h.2.2 ‹_›
    · trivial
  · have h := step x hx
    rw [he] at h
    exact h

end Flag

/-! ## `for` and `while` -/

section Loop

variable {Γc Γ₁ Γu : Ctx} {hc : Ext Γ Γc} {pre : TStep C Γ Γc} {c : Val C Γc .bool}
  {h₁ : Ext Γ Γ₁} {body : XStep C Γ Γ₁} {hu : Ext Γ Γu} {u : TStep C Γ Γu}
  {E : THalt → Prop} {I Q R : State C Γ → Prop}

/-- One turn of `XRun.loop`: the condition, the body, then the update unless
the body broke or returned. -/
theorem loop_turn {I' B K : State C Γ → Prop} {H : HTy} {o : Out C H Γ}
    (cond : CondPost E hc pre c B Q o.st)
    (hbody : ∀ τ, B τ → Post E (body τ) (BodyPost h₁ K Q R))
    (upd : ∀ τ, K τ → Post E (u τ) fun o => I' (o.st.drop hu)) :
    Post E (do
      let (o, b) ← XRun.cond hc pre c o
      if b then
        let (o', k) ← XRun.turn h₁ body o
        match k with
        | .go => do pure (← XRun.upd hu u o', .go)
        | k => pure (o', k)
      else pure (o, .done)) (TurnPost I' Q R) := by
  refine Post.bind (cond_post cond) fun x hx => ?_
  obtain ⟨o, b⟩ := x
  cases b with
  | false => exact hx
  | true =>
    refine Post.bind (turn_post (hbody o.st hx)) fun y hy => ?_
    obtain ⟨o', k⟩ := y
    cases k with
    | done => exact hy
    | ret => exact hy
    | go => exact Post.bind (Post.map (upd o'.st hy) fun _ h => h) fun _ h => h

/-- **The invariant rule for `XRun.loop`.**  The loop ends in its
postcondition or halts in `E`, which contains `diverge`. -/
theorem loop_invariant {B K : State C Γ → Prop} (hdiv : E .diverge)
    (cond : ∀ τ, I τ → CondPost E hc pre c B Q τ)
    (hbody : ∀ τ, B τ → Post E (body τ) (BodyPost h₁ K Q R))
    (upd : ∀ τ, K τ → Post E (u τ) fun o => I (o.st.drop hu)) {σ : State C Γ} (hI : I σ) :
    Post E (XRun.loop hc pre c h₁ body hu u σ) (LoopPost Q R) :=
  flag_invariant hdiv (fun o ho => loop_turn (cond o.st ho) hbody upd) hI

/-- **Partial correctness of `XRun.loop`**: a run that succeeds ends in the
postcondition.  Nothing is claimed of a run that fails or diverges. -/
theorem loop_partial {B K : State C Γ → Prop}
    (cond : ∀ τ, I τ → CondPost (fun _ => True) hc pre c B Q τ)
    (hbody : ∀ τ, B τ → Post (fun _ => True) (body τ) (BodyPost h₁ K Q R))
    (upd : ∀ τ, K τ → Post (fun _ => True) (u τ) fun o => I (o.st.drop hu))
    {σ : State C Γ} (hI : I σ) {x : XOut C σ.H Γ Γ}
    (hx : XRun.loop hc pre c h₁ body hu u σ = .ok x) : LoopPost Q R x :=
  (loop_invariant trivial cond hbody upd hI).of_ok hx

/-- **The measure rule for `XRun.loop`.**  `B b` and `K b` may speak of the
measure `b` at the start of the turn; a turn that goes on ends below it.  The
loop ends in its postcondition or halts as a part of a turn may, in `E`. -/
theorem loop_measure {rel : β → β → Prop} (wf : WellFounded rel) (rank : State C Γ → β)
    {B K : β → State C Γ → Prop}
    (cond : ∀ τ, I τ → CondPost E hc pre c (B (rank τ)) Q τ)
    (hbody : ∀ b τ, B b τ → Post E (body τ) (BodyPost h₁ (K b) Q R))
    (upd : ∀ b τ, K b τ →
      Post E (u τ) fun o => I (o.st.drop hu) ∧ rel (rank (o.st.drop hu)) b)
    {σ : State C Γ} (hI : I σ) :
    Post E (XRun.loop hc pre c h₁ body hu u σ) (LoopPost Q R) :=
  flag_measure wf rank (fun o ho => loop_turn (cond o.st ho) (hbody _) (upd _)) hI

/-- **Total correctness of `XRun.loop`**: when no part of a turn halts and the
measure decreases, the loop succeeds in its postcondition. -/
theorem loop_total {rel : β → β → Prop} (wf : WellFounded rel) (rank : State C Γ → β)
    {B K : β → State C Γ → Prop}
    (cond : ∀ τ, I τ → CondPost (fun _ => False) hc pre c (B (rank τ)) Q τ)
    (hbody : ∀ b τ, B b τ → Post (fun _ => False) (body τ) (BodyPost h₁ (K b) Q R))
    (upd : ∀ b τ, K b τ →
      Post (fun _ => False) (u τ) fun o => I (o.st.drop hu) ∧ rel (rank (o.st.drop hu)) b)
    {σ : State C Γ} (hI : I σ) :
    ∃ x, XRun.loop hc pre c h₁ body hu u σ = .ok x ∧ LoopPost Q R x :=
  (loop_measure wf rank cond hbody upd hI).total

end Loop

/-! ## `do … while` -/

section DoWhile

variable {Γ₁ Γc : Ctx} {h₁ : Ext Γ Γ₁} {body : XStep C Γ Γ₁} {hc : Ext Γ Γc}
  {pre : TStep C Γ Γc} {c : Val C Γc .bool} {E : THalt → Prop} {I Q R : State C Γ → Prop}

/-- One turn of `XRun.doWhile`: the body, then the condition unless the body
broke or returned. -/
theorem doWhile_turn {I' K : State C Γ → Prop} {H : HTy} {o : Out C H Γ}
    (hbody : Post E (body o.st) (BodyPost h₁ K Q R))
    (cond : ∀ τ, K τ → CondPost E hc pre c I' Q τ) :
    Post E (do
      let (o', k) ← XRun.turn h₁ body o
      match k with
      | .go => do
        let (o'', b) ← XRun.cond hc pre c o'
        pure (o'', if b then .go else .done)
      | k => pure (o', k)) (TurnPost I' Q R) := by
  refine Post.bind (turn_post hbody) fun y hy => ?_
  obtain ⟨o', k⟩ := y
  cases k with
  | done => exact hy
  | ret => exact hy
  | go =>
    refine Post.bind (cond_post (cond o'.st hy)) fun x hx => ?_
    obtain ⟨o'', b⟩ := x
    cases b <;> exact hx

/-- **The invariant rule for `XRun.doWhile`.**  The loop ends in its
postcondition or halts in `E`, which contains `diverge`. -/
theorem doWhile_invariant {K : State C Γ → Prop} (hdiv : E .diverge)
    (hbody : ∀ τ, I τ → Post E (body τ) (BodyPost h₁ K Q R))
    (cond : ∀ τ, K τ → CondPost E hc pre c I Q τ) {σ : State C Γ} (hI : I σ) :
    Post E (XRun.doWhile h₁ body hc pre c σ) (LoopPost Q R) :=
  flag_invariant hdiv (fun o ho => doWhile_turn (hbody o.st ho) cond) hI

/-- **Partial correctness of `XRun.doWhile`**: a run that succeeds ends in the
postcondition.  Nothing is claimed of a run that fails or diverges. -/
theorem doWhile_partial {K : State C Γ → Prop}
    (hbody : ∀ τ, I τ → Post (fun _ => True) (body τ) (BodyPost h₁ K Q R))
    (cond : ∀ τ, K τ → CondPost (fun _ => True) hc pre c I Q τ) {σ : State C Γ} (hI : I σ)
    {x : XOut C σ.H Γ Γ} (hx : XRun.doWhile h₁ body hc pre c σ = .ok x) : LoopPost Q R x :=
  (doWhile_invariant trivial hbody cond hI).of_ok hx

/-- **The measure rule for `XRun.doWhile`.**  `K b` may speak of the measure
`b` at the start of the turn; a true condition leaves a state below it.  The
loop ends in its postcondition or halts as a part of a turn may, in `E`. -/
theorem doWhile_measure {rel : β → β → Prop} (wf : WellFounded rel) (rank : State C Γ → β)
    {K : β → State C Γ → Prop}
    (hbody : ∀ τ, I τ → Post E (body τ) (BodyPost h₁ (K (rank τ)) Q R))
    (cond : ∀ b τ, K b τ → CondPost E hc pre c (fun τ' => I τ' ∧ rel (rank τ') b) Q τ)
    {σ : State C Γ} (hI : I σ) :
    Post E (XRun.doWhile h₁ body hc pre c σ) (LoopPost Q R) :=
  flag_measure wf rank (fun o ho => doWhile_turn (hbody o.st ho) (cond _)) hI

/-- **Total correctness of `XRun.doWhile`**: when no part of a turn halts and
the measure decreases, the loop succeeds in its postcondition. -/
theorem doWhile_total {rel : β → β → Prop} (wf : WellFounded rel) (rank : State C Γ → β)
    {K : β → State C Γ → Prop}
    (hbody : ∀ τ, I τ → Post (fun _ => False) (body τ) (BodyPost h₁ (K (rank τ)) Q R))
    (cond : ∀ b τ, K b τ →
      CondPost (fun _ => False) hc pre c (fun τ' => I τ' ∧ rel (rank τ') b) Q τ)
    {σ : State C Γ} (hI : I σ) :
    ∃ x, XRun.doWhile h₁ body hc pre c σ = .ok x ∧ LoopPost Q R x :=
  (doWhile_measure wf rank hbody cond hI).total

end DoWhile

/-! ## A checked example with `break` and `continue` -/

namespace Check

def C0 : Contract := {vars := []}
abbrev G : Ctx := [.val .bool]

/-- The local `b`. -/
def flag (τ : State C0 G) : Bool := TEnv.get (.here : Idx G (.val .bool)) τ.env

/-- `{ if (b) { continue; } break; }`. -/
def body : XProg C0 G G :=
  .cons (.ite (.simple (.local .here)) (.cons .cont .nil) .nil) (.cons .brk .nil)

/-- `for (; true; b = false) { if (b) { continue; } break; }`. -/
def forLoop : XStmt C0 G G :=
  .loop .auto .nil (.simple (.bool true)) body
    (.cons (.assignLocal .here (.simple (.bool false))) .nil)

/-- `do { if (b) { continue; } break; } while (true);`. -/
def doLoop : XStmt C0 G G := .doWhile .auto body .nil (.simple (.bool true))

theorem body_run (τ : State C0 G) :
    body.run τ = .ok (.jump (if flag τ then .cont else .brk) ⟨τ, List.prefix_refl _⟩) := by
  have h : body.run τ = XRun.seq .refl (fun τ =>
      if flag τ then .ok (.jump .cont ⟨τ, List.prefix_refl _⟩)
      else .ok (.normal ⟨τ, List.prefix_refl _⟩))
      (fun τ => .ok (.jump .brk ⟨τ, List.prefix_refl _⟩)) τ := rfl
  rw [h]
  simp only [XRun.seq]
  cases flag τ <;> rfl

/-- The body `continue`s with `b` true and `break`s with `b` false. -/
theorem body_post {E : THalt → Prop} {K Q R : State C0 G → Prop} {τ : State C0 G}
    (hK : flag τ = true → K τ) (hQ : flag τ = false → Q τ) :
    Post E (body.run τ) (BodyPost body.ext K Q R) := by
  rw [body_run]
  cases h : flag τ with
  | true => exact hK h
  | false => exact hQ h

/-- **`forLoop` succeeds from every state, normally, with `b` false**: the
`continue` goes on to the update, which decreases the measure, and the `break`
ends the loop. -/
theorem forLoop_total (σ : State C0 G) :
    ∃ x, forLoop.run σ = .ok x ∧ LoopPost (fun τ => flag τ = false) (fun _ => False) x :=
  loop_total (I := fun _ => True) (B := fun b τ => (flag τ).toNat = b) (K := fun b _ => b = 1)
    Nat.lt_wfRel.wf (fun τ => (flag τ).toNat) (fun _ _ => by exact rfl)
    (fun _ τ hb => body_post (fun h => by rw [← hb, h]; rfl) id)
    (fun _ _ hb => by subst hb; exact ⟨trivial, Nat.zero_lt_one⟩) trivial

/-- Partial correctness of `doLoop`: if it succeeds, `b` is false. -/
theorem doLoop_partial {σ : State C0 G} {x : XOut C0 σ.H G G} (hx : doLoop.run σ = .ok x) :
    LoopPost (fun τ => flag τ = false) (fun _ => False) x :=
  doWhile_partial (I := fun _ => True) (K := fun _ => True)
    (fun _ _ => body_post (fun _ => trivial) id) (fun _ _ => by exact trivial) trivial hx

/-- `doLoop` diverges from `b` true, so the partial rule cannot claim success. -/
theorem doLoop_diverges {σ : State C0 G} (h : flag σ = true) :
    doLoop.run σ = .error .diverge := by
  have hp : Post (· = .diverge) (doLoop.run σ) (LoopPost (fun _ => False) (fun _ => False)) :=
    doWhile_invariant (E := (· = .diverge)) (I := fun τ => flag τ = true)
      (K := fun τ => flag τ = true) rfl
      (fun _ hI => body_post (fun _ => hI) fun hf => nomatch hI.symm.trans hf)
      (fun _ hK => by exact hK) h
  revert hp
  cases doLoop.run σ with
  | error e => exact fun h => congrArg _ h
  | ok x =>
    match x with
    | .normal _ | .jump .ret _ | .jump .brk _ | .jump .cont _ => exact fun h => h.elim

end Check

end Solidity.SurfaceLoop

/-- info: 'Solidity.SurfaceLoop.loop_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.loop_invariant
/-- info: 'Solidity.SurfaceLoop.loop_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.loop_partial
/-- info: 'Solidity.SurfaceLoop.loop_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.loop_measure
/-- info: 'Solidity.SurfaceLoop.loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.loop_total
/-- info: 'Solidity.SurfaceLoop.doWhile_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.doWhile_invariant
/-- info: 'Solidity.SurfaceLoop.doWhile_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.doWhile_partial
/-- info: 'Solidity.SurfaceLoop.doWhile_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.doWhile_measure
/-- info: 'Solidity.SurfaceLoop.doWhile_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.doWhile_total
/-- info: 'Solidity.SurfaceLoop.Check.forLoop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.Check.forLoop_total
/-- info: 'Solidity.SurfaceLoop.Check.doLoop_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.Check.doLoop_partial
/-- info: 'Solidity.SurfaceLoop.Check.doLoop_diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SurfaceLoop.Check.doLoop_diverges
