import Solidity.Semantics.Surface.Run

/-!
# The turns of the source `do … while` loop

Facts about `XRun.doWhile` alone (`Semantics/Surface/Run.lean`); the lowered
loop does not occur here.  A loop state is a pair of the outcome so far and the
stop flag.

* The turn: `XRun.doWhileTurn`, `XRun.doWhileGoes` (the loop's test),
  `XRun.doWhileRun` (the loop from any state) and `XRun.doWhile_eq_leave`.
* Where the condition starts: `XRun.DoWhileReaches`, whose constructors
  `normal` (the body's locals popped) and `cont` are the two ways to reach it.
* One turn, the body stopping it: `XRun.doWhileTurn_body_error`,
  `XRun.doWhileTurn_brk`, `XRun.doWhileTurn_ret`.
* One turn, the condition reached: `XRun.doWhileTurn_reaches` (prefix and
  condition run), `XRun.doWhileTurn_pre_error`, `XRun.doWhileTurn_cond_error`,
  `XRun.doWhileTurn_cond` (the condition is the flag), its cases
  `XRun.doWhileTurn_true` and `XRun.doWhileTurn_false`.
* Turns in sequence: `XRun.doWhileRun_go`, `XRun.doWhileRun_stop`.
* The first turn: `XRun.doWhile_first`; it decides the loop when it halts
  (`XRun.doWhile_error`) or stops (`XRun.doWhile_stop`); so does a body that
  halts, breaks or returns at once: `XRun.doWhile_body_error`,
  `XRun.doWhile_brk`, `XRun.doWhile_ret`.
* The body replaced: `XRun.doWhile_congr`.
-/

namespace Solidity.XRun

variable {C : Contract} {Γ Γ₁ Γc : Ctx} {H : HTy}

/-! ## The turn named -/

/-- One turn of `do body while (c)`: the body, then the prefix and the
condition unless the body stopped the loop. -/
def doWhileTurn (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hc : Ext Γ Γc) (pre : TStep C Γ Γc)
    (c : Val C Γc .bool) (x : Out C H Γ × Stop) : TRes (Out C H Γ × Stop) := do
  let (o', k) ← turn h₁ body x.1
  match k with
  | .go => do
    let (o'', b) ← cond hc pre c o'
    pure (o'', if b then .go else .done)
  | k => pure (o', k)

/-- The loop's test: the flag says go on. -/
def doWhileGoes (x : Out C H Γ × Stop) : TRes Bool := .ok (x.2 == .go)

/-- The loop from any loop state. -/
noncomputable def doWhileRun (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (hc : Ext Γ Γc)
    (pre : TStep C Γ Γc) (c : Val C Γc .bool) : Out C H Γ × Stop → TRes (Out C H Γ × Stop) :=
  TLoop.run (doWhileTurn h₁ body hc pre c) doWhileGoes

variable {h₁ : Ext Γ Γ₁} {body : XStep C Γ Γ₁} {hc : Ext Γ Γc} {pre : TStep C Γ Γc}
  {c : Val C Γc .bool}

/-- **The loop is its turn, run from the start with the flag at `go`.** -/
theorem doWhile_eq_leave (σ : State C Γ) :
    doWhile h₁ body hc pre c σ =
      leave (TLoop.run (doWhileTurn h₁ body hc pre c) doWhileGoes
        (⟨σ, List.prefix_refl _⟩, .go)) := by
  unfold doWhile doWhileTurn doWhileGoes
  rfl

/-! ## One turn: the body stops it -/

variable {x : Out C H Γ × Stop}

/-- The body halts: so does the turn. -/
theorem doWhileTurn_body_error {e : THalt} (h : body x.1.st = .error e) :
    doWhileTurn h₁ body hc pre c x = .error e := by
  simp only [doWhileTurn, turn, h]; rfl

/-- The body breaks: the loop is done; the prefix and the condition do not run. -/
theorem doWhileTurn_brk {o : Out C x.1.st.H Γ} (h : body x.1.st = .ok (.jump .brk o)) :
    doWhileTurn h₁ body hc pre c x = .ok (x.1.cat o, .done) := by
  simp only [doWhileTurn, turn, h]; rfl

/-- The body returns: so does the loop; the prefix and the condition do not run. -/
theorem doWhileTurn_ret {o : Out C x.1.st.H Γ} (h : body x.1.st = .ok (.jump .ret o)) :
    doWhileTurn h₁ body hc pre c x = .ok (x.1.cat o, .ret) := by
  simp only [doWhileTurn, turn, h]; rfl

/-! ## One turn: the condition reached -/

/-- From `a` the body reaches the condition in `o`: it ends normally, its
locals popped, or by `continue`; the heap it grew is grown from `a`'s. -/
inductive DoWhileReaches (h₁ : Ext Γ Γ₁) (body : XStep C Γ Γ₁) (a : Out C H Γ) :
    Out C H Γ → Prop where
  | normal {o : Out C a.st.H Γ₁} (h : body a.st = .ok (.normal o)) :
    DoWhileReaches h₁ body a (Out.drop h₁ (a.cat o))
  | cont {o : Out C a.st.H Γ} (h : body a.st = .ok (.jump .cont o)) :
    DoWhileReaches h₁ body a (a.cat o)

variable {o : Out C H Γ}

/-- The body ends normally or by `continue`: the prefix and the condition run
from there, and the condition says whether the loop goes on. -/
theorem doWhileTurn_reaches (h : DoWhileReaches h₁ body x.1 o) :
    doWhileTurn h₁ body hc pre c x =
      (cond hc pre c o).map fun r => (r.1, if r.2 then .go else .done) := by
  cases h with
  | normal h =>
    simp only [doWhileTurn, turn, h, Except.map]
    show (cond hc pre c _ >>= _) = _
    cases cond hc pre c _ <;> rfl
  | cont h =>
    simp only [doWhileTurn, turn, h, Except.map]
    show (cond hc pre c _ >>= _) = _
    cases cond hc pre c _ <;> rfl

/-- The prefix halts: so does the turn. -/
theorem doWhileTurn_pre_error (h : DoWhileReaches h₁ body x.1 o) {e : THalt}
    (hp : pre o.st = .error e) : doWhileTurn h₁ body hc pre c x = .error e := by
  simp only [doWhileTurn_reaches h, cond, hp]; rfl

variable {o₂ : Out C o.st.H Γc}

/-- The condition halts: so does the turn. -/
theorem doWhileTurn_cond_error (h : DoWhileReaches h₁ body x.1 o) (hp : pre o.st = .ok o₂)
    {e : THalt} (hv : c.evalT o₂.st = .error e) :
    doWhileTurn h₁ body hc pre c x = .error e := by
  simp only [doWhileTurn_reaches h, cond, hp, bind, Except.bind, hv]; rfl

/-- The condition is read: it is the flag, the prefix's locals popped. -/
theorem doWhileTurn_cond (h : DoWhileReaches h₁ body x.1 o) (hp : pre o.st = .ok o₂)
    {v : PrimTy.bool.Denote} (hv : c.evalT o₂.st = .ok v) :
    doWhileTurn h₁ body hc pre c x =
      .ok (Out.drop hc (o.cat o₂), if boolT v then .go else .done) := by
  simp only [doWhileTurn_reaches h, cond, hp, bind, Except.bind, hv]; rfl

/-- The condition is true: the loop goes on. -/
theorem doWhileTurn_true (h : DoWhileReaches h₁ body x.1 o) (hp : pre o.st = .ok o₂)
    {v : PrimTy.bool.Denote} (hv : c.evalT o₂.st = .ok v) (hb : boolT v = true) :
    doWhileTurn h₁ body hc pre c x = .ok (Out.drop hc (o.cat o₂), .go) :=
  (doWhileTurn_cond h hp hv).trans (by rw [if_pos hb])

/-- The condition is false: the loop is done. -/
theorem doWhileTurn_false (h : DoWhileReaches h₁ body x.1 o) (hp : pre o.st = .ok o₂)
    {v : PrimTy.bool.Denote} (hv : c.evalT o₂.st = .ok v) (hb : boolT v = false) :
    doWhileTurn h₁ body hc pre c x = .ok (Out.drop hc (o.cat o₂), .done) :=
  (doWhileTurn_cond h hp hv).trans (by rw [if_neg (Bool.eq_false_iff.mp hb)])

/-! ## Turns in sequence -/

/-- A stopped loop stays as it is. -/
theorem doWhileRun_stop {k : Stop} (hk : k ≠ .go) :
    doWhileRun h₁ body hc pre c (o, k) = .ok (o, k) := by
  rw [doWhileRun, TLoop.run_unfold]
  cases k with
  | go => exact absurd rfl hk
  | done => rfl
  | ret => rfl

/-- A loop that goes on takes a turn, then runs from where it ends. -/
theorem doWhileRun_go :
    doWhileRun h₁ body hc pre c (o, .go) =
      doWhileTurn h₁ body hc pre c (o, .go) >>= doWhileRun h₁ body hc pre c := by
  rw [doWhileRun, TLoop.run_unfold]
  simp only [TLoop.step, show doWhileGoes (o, Stop.go) = .ok true from rfl]
  cases doWhileTurn h₁ body hc pre c (o, .go) <;> rfl

/-! ## The first turn -/

variable {σ : State C Γ}

/-- **The body runs at least once**: the loop is its first turn, whatever the
condition says at the start, then the loop from where that turn ends. -/
theorem doWhile_first (σ : State C Γ) :
    doWhile h₁ body hc pre c σ =
      leave (doWhileTurn h₁ body hc pre c (⟨σ, List.prefix_refl _⟩, .go) >>=
        doWhileRun h₁ body hc pre c) :=
  (doWhile_eq_leave σ).trans (congrArg leave doWhileRun_go)

/-- The first turn halts: so does the loop. -/
theorem doWhile_error {e : THalt}
    (h : doWhileTurn h₁ body hc pre c (⟨σ, List.prefix_refl _⟩, .go) = .error e) :
    doWhile h₁ body hc pre c σ = .error e := by
  rw [doWhile_first, h]; rfl

/-- The first turn stops: the loop ends there. -/
theorem doWhile_stop {o : Out C σ.H Γ} {k : Stop}
    (h : doWhileTurn h₁ body hc pre c (⟨σ, List.prefix_refl _⟩, .go) = .ok (o, k))
    (hk : k ≠ .go) : doWhile h₁ body hc pre c σ = leave (.ok (o, k)) := by
  rw [doWhile_first, h]
  exact congrArg leave (doWhileRun_stop hk)

/-- The body halts at once: so does the loop. -/
theorem doWhile_body_error {e : THalt} (h : body σ = .error e) :
    doWhile h₁ body hc pre c σ = .error e :=
  doWhile_error (doWhileTurn_body_error h)

/-- The body breaks at once: the loop ends normally there. -/
theorem doWhile_brk {o : Out C σ.H Γ} (h : body σ = .ok (.jump .brk o)) :
    doWhile h₁ body hc pre c σ = .ok (.normal o) :=
  doWhile_stop (doWhileTurn_brk h) (by decide)

/-- The body returns at once: so does the loop. -/
theorem doWhile_ret {o : Out C σ.H Γ} (h : body σ = .ok (.jump .ret o)) :
    doWhile h₁ body hc pre c σ = .ok (.jump .ret o) :=
  doWhile_stop (doWhileTurn_ret h) (by decide)

/-! ## The body replaced -/

/-- **A body that agrees on every state gives the same loop.** -/
theorem doWhile_congr {body' : XStep C Γ Γ₁} (h : ∀ τ, body τ = body' τ) :
    doWhile h₁ body hc pre c = doWhile h₁ body' hc pre c := by
  rw [show body = body' from funext h]

end Solidity.XRun

/-! ## Axioms -/

/-- info: 'Solidity.XRun.doWhile_eq_leave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhile_eq_leave
/-- info: 'Solidity.XRun.doWhileTurn_body_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileTurn_body_error
/-- info: 'Solidity.XRun.doWhileTurn_brk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileTurn_brk
/-- info: 'Solidity.XRun.doWhileTurn_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileTurn_ret
/-- info: 'Solidity.XRun.doWhileTurn_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileTurn_reaches
/-- info: 'Solidity.XRun.doWhileTurn_pre_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileTurn_pre_error
/-- info: 'Solidity.XRun.doWhileTurn_cond_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileTurn_cond_error
/-- info: 'Solidity.XRun.doWhileTurn_cond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileTurn_cond
/-- info: 'Solidity.XRun.doWhileTurn_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileTurn_true
/-- info: 'Solidity.XRun.doWhileTurn_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileTurn_false
/-- info: 'Solidity.XRun.doWhileRun_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileRun_stop
/-- info: 'Solidity.XRun.doWhileRun_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhileRun_go
/-- info: 'Solidity.XRun.doWhile_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhile_first
/-- info: 'Solidity.XRun.doWhile_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhile_error
/-- info: 'Solidity.XRun.doWhile_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhile_stop
/-- info: 'Solidity.XRun.doWhile_body_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhile_body_error
/-- info: 'Solidity.XRun.doWhile_brk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhile_brk
/-- info: 'Solidity.XRun.doWhile_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhile_ret
/-- info: 'Solidity.XRun.doWhile_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XRun.doWhile_congr
