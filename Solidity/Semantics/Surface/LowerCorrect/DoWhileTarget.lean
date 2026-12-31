import Solidity.Semantics.DeferredSource
import Solidity.Semantics.Surface.Lower

/-!
# The lowered `do … while` loop: its shape and its run

Facts about the output of `XStmt.lower` on `.doWhile` (`Surface/Lower.lean`)
alone; nothing here relates it to the surface run.  Everything is in
`Solidity.XLower.DoWhile`, over an arbitrary lowered body.

* **Shape.**  `cond`, `rest`, `iter`: the condition part, what follows the
  body, and one iteration (`iter_ext`: its locals are the body's); `goes` is
  the lowering's `goOn` after the body.  `block`: the flags around one
  `Stmt.loop` on `go`.
  `lowered`: that block for a source prefix, condition and annotation.
  `lower_eq`, `lower_ok_iff`: what the lowering of `.doWhile` is.
* **The block's run.**  `flagsExt`, `enter`: the three flags pushed, `break`
  and `continue` unset, `go` set (`enter_flags`, `enter_drop`).  `turn`: an
  iteration with its locals popped.  `loopRun`: `TLoop.run` on it.
  `block_run` (`lowered_run` for `lowered`), with `block_ok` for its ends and `block_error_iff` for its
  halts, `diverge` included.
* **An iteration's run.**  `resume`, `resume_drop`: the state after
  `continue := false`.  `cond_run`: the condition part.  `turn_run`: all of an
  iteration in one equation.  Read off it: `turn_again` and `turn_stop` where
  it ends, `turn_body_error`, `turn_pre_error` and `turn_cond_error` where it
  halts.  All but `turn_body_error` take the value of `goes` as a hypothesis.
-/

namespace Solidity.XLower.DoWhile

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx}

/-! ## Shape -/

/-- The condition part of an iteration, past the body's locals `hb`: the
prefix, then `go := c` in its scope. -/
def cond (hb : Ext (loopCtx Γ) Γ₁) (pre : Prog C Γ₁ Γ₂) (c : Val C Γ₂ .bool) : Prog C Γ₁ Γ₂ :=
  pre.join (one (.assignLocal ((go.ext hb).ext pre.ext) c))

/-- Whether the condition is evaluated after the body, whose locals are
`hb`: neither `return` nor `break` is set. -/
abbrev goes (f : Flags Γ) (hb : Ext (loopCtx Γ) Γ₁) : Val C Γ₁ .bool :=
  goOn ((inner f).ret.ext hb) ((Idx.here.there.there : Idx (loopCtx Γ) (.val .bool)).ext hb)

/-- What follows the body in an iteration: `continue := false`, then the
condition part if `goes` holds, else `go := false`. -/
def rest (f : Flags Γ) (hb : Ext (loopCtx Γ) Γ₁) (pre : Prog C Γ₁ Γ₂) (c : Val C Γ₂ .bool) :
    Prog C Γ₁ Γ₁ :=
  .cons (set ((Idx.here.there : Idx (loopCtx Γ) (.val .bool)).ext hb) false)
    (one (.ite (goes f hb) (cond hb pre c) (one (set (go.ext hb) false))))

/-- **One iteration** of the lowered loop: the body, then `rest`. -/
def iter (f : Flags Γ) (body : Prog C (loopCtx Γ) Γ₁) (pre : Prog C Γ₁ Γ₂) (c : Val C Γ₂ .bool) :
    Prog C (loopCtx Γ) Γ₁ :=
  body.join (rest f body.ext pre c)

/-- The three flags declared around one loop on `go`, in a block. -/
def block (a : LoopAnn C (loopCtx Γ)) (it : Prog C (loopCtx Γ) Γ₁) : Stmt C Γ Γ :=
  .block (declFlags (one (.loop a (flag go) it)))

/-- **The lowered `do body while (c)`** for a lowered body: the source's
prefix and condition weakened past the flags and the body's locals. -/
def lowered {Γs Γc : Ctx} (th : Thin Γs Γ) (f : Flags Γ) (a : LoopAnn C Γs)
    (body : Prog C (loopCtx Γ) Γ₁) (pre : Prog C Γs Γc) (c : Val C Γc .bool) : Stmt C Γ Γ :=
  let p := pre.wk ((past th).trans (Thin.ofExt body.ext))
  block (a.wk (past th)) (iter f body p.2.2 (c.wk p.2.1))

section Lower

variable {Γs Γb Γc : Ctx} (th : Thin Γs Γ) (f : Flags Γ) (a : LoopAnn C Γs) (body : XProg C Γs Γb)
  (pre : Prog C Γs Γc) (c : Val C Γc .bool)

/-- The lowering of `.doWhile` is that of its body, `lowered` around it: a
refusal is the body's. -/
theorem lower_eq : XStmt.lower th f (.doWhile a body pre c) =
    (XProg.lower (past th) (inner f) body).map fun b =>
      ⟨Γ, th, one (lowered th f a b.2 pre c), true⟩ := by
  rw [XStmt.lower]
  cases XProg.lower (past th) (inner f) body <;> rfl

/-- **Inversion**: `.doWhile` lowers to `r` exactly when its body lowers to
some `body'`, and `r` is `lowered` of `body'`, the context and thinning
unchanged and the may-flag set. -/
theorem lower_ok_iff (r : (Γt' : Ctx) × Thin Γs Γt' × Prog C Γ Γt' × Bool) :
    XStmt.lower th f (.doWhile a body pre c) = .ok r ↔
      ∃ (Γ₁ : Ctx) (body' : Prog C (loopCtx Γ) Γ₁),
        XProg.lower (past th) (inner f) body = .ok ⟨Γ₁, body'⟩ ∧
        r = ⟨Γ, th, one (lowered th f a body' pre c), true⟩ := by
  rw [lower_eq]
  cases XProg.lower (past th) (inner f) body with
  | error e => exact ⟨nofun, fun ⟨_, _, h, _⟩ => nomatch h⟩
  | ok b =>
    constructor
    · intro h
      exact ⟨b.1, b.2, rfl, (Except.ok.inj h).symm⟩
    · rintro ⟨_, _, h, rfl⟩
      cases h
      rfl

end Lower

/-! ## The run of the block -/

/-- The locals the block pushes: the three flags. -/
def flagsExt : Ext Γ (loopCtx Γ) := .push (.push (.push .refl))

/-- The state the loop starts in: `break` and `continue` unset, `go` set. -/
def enter (σ : State C Γ) : State C (loopCtx Γ) :=
  ((σ.push (t := .val .bool) false).push (t := .val .bool) false).push (t := .val .bool) true

/-- The flags as declared. -/
theorem enter_flags (σ : State C Γ) :
    TEnv.get (.there (.there .here) : Idx (loopCtx Γ) (.val .bool)) (enter σ).env = false ∧
    TEnv.get (.there .here : Idx (loopCtx Γ) (.val .bool)) (enter σ).env = false ∧
    TEnv.get (go (Γ := Γ)) (enter σ).env = true := ⟨rfl, rfl, rfl⟩

/-- Popping the declared flags gives the state back. -/
theorem enter_drop (σ : State C Γ) : (enter σ).drop flagsExt = σ := rfl

/-- An iteration as the loop runs it: its locals popped at its end. -/
def turn (it : Prog C (loopCtx Γ) Γ₁) (τ : State C (loopCtx Γ)) : TRes (Out C τ.H (loopCtx Γ)) :=
  (it.run τ).map (Out.drop it.ext)

/-- The loop from the declared flags: `TLoop.run` on `turn` while `go`. -/
noncomputable def loopRun (it : Prog C (loopCtx Γ) Γ₁) (σ : State C Γ) :
    TRes (Out C σ.H (loopCtx Γ)) :=
  TLoop.run (fun o : Out C σ.H (loopCtx Γ) => (turn it o.st).map (Out.cat o))
    (fun o => (flag go).evalT o.st) ⟨enter σ, List.prefix_refl _⟩

private theorem run_one {Γ' : Ctx} (s : Stmt C Γ Γ') (σ : State C Γ) : (one s).run σ = s.run σ := by
  show TRun.seq s.runR TRun.nil σ = s.runR σ
  unfold TRun.seq
  cases s.runR σ <;> rfl

private theorem map_cat_refl (σ : State C Γ) (r : TRes (Out C σ.H Γ₁)) :
    r.map (Out.cat ⟨σ, List.prefix_refl _⟩) = r := by
  cases r <;> rfl

private theorem decl_run (x : Var) (b : Bool) (P : Prog C (.val .bool :: Γ) Γ₁) (σ : State C Γ) :
    (Prog.cons (.declLocal .bool x (some (.simple (.bool b)))) P).run σ =
      P.run (σ.push (t := .val .bool) b) :=
  (Prog.run_cons_ok (σ := σ) (o := ⟨σ.push (t := .val .bool) b, List.prefix_refl _⟩) rfl).trans
    (map_cat_refl (σ.push (t := .val .bool) b) _)

/-- **The run of the block**: the loop from the declared flags, the flags
popped at its end. -/
theorem block_run (a : LoopAnn C (loopCtx Γ)) (it : Prog C (loopCtx Γ) Γ₁) (σ : State C Γ) :
    (block a it).run σ = (loopRun it σ).map (Out.drop flagsExt) := by
  have hl : (Stmt.loop a (flag go) it).run (enter σ) = loopRun it σ := by
    rw [Stmt.run_loop, loopRun]
    congr 1
    funext o
    simp only [turn]
    cases it.run o.st <;> rfl
  have hd : (declFlags (one (.loop a (flag go) it))).run σ = loopRun it σ := by
    rw [← hl, ← run_one]
    exact (decl_run _ false _ σ).trans ((decl_run _ false _ (σ.push (t := .val .bool) false)).trans
      (decl_run _ true _ ((σ.push (t := .val .bool) false).push (t := .val .bool) false)))
  show ((declFlags (one (.loop a (flag go) it))).run σ).map _ = _
  rw [hd]
  rfl

/-- `block_run` for the lowering's own output. -/
theorem lowered_run {Γs Γc : Ctx} (th : Thin Γs Γ) (f : Flags Γ) (a : LoopAnn C Γs)
    (body : Prog C (loopCtx Γ) Γ₁) (pre : Prog C Γs Γc) (c : Val C Γc .bool) (σ : State C Γ) :
    (lowered th f a body pre c).run σ =
      (loopRun (iter f body (pre.wk ((past th).trans (Thin.ofExt body.ext))).2.2
        (c.wk (pre.wk ((past th).trans (Thin.ofExt body.ext))).2.1)) σ).map (Out.drop flagsExt) :=
  block_run _ _ σ

/-- Where the loop ends, the block ends there, the flags popped. -/
theorem block_ok {a : LoopAnn C (loopCtx Γ)} {it : Prog C (loopCtx Γ) Γ₁} {σ : State C Γ}
    {o : Out C σ.H (loopCtx Γ)} (h : loopRun it σ = .ok o) :
    (block a it).run σ = .ok (o.drop flagsExt) := by
  rw [block_run, h]
  rfl

/-- The block halts exactly as the loop halts, `diverge` included. -/
theorem block_error_iff (a : LoopAnn C (loopCtx Γ)) (it : Prog C (loopCtx Γ) Γ₁) (σ : State C Γ)
    (e : THalt) : (block a it).run σ = .error e ↔ loopRun it σ = .error e := by
  rw [block_run]
  cases loopRun it σ with
  | error => exact ⟨fun h => congrArg _ (Except.error.inj h),
      fun h => congrArg _ (Except.error.inj h)⟩
  | ok => exact ⟨nofun, nofun⟩

/-! ## The run of an iteration -/

private theorem drop_setLocal {t : LTy} (i : Idx Γ t) {Δ : Ctx} (h : Ext Γ Δ) (σ : State C Δ)
    (v : t.TDenote C σ.H) :
    (σ.setLocal (i.ext h) v).drop h = (σ.drop h).setLocal i v := by
  have he : ∀ {Δ : Ctx} (h : Ext Γ Δ) (e : TEnv C σ.H Δ),
      TEnv.drop h (TEnv.set (i.ext h) v e) = TEnv.set i v (TEnv.drop h e) := by
    intro Δ h
    induction h with
    | refl => exact fun _ => rfl
    | push _ ih => exact fun e => ih e.2
  simp only [State.setLocal, State.drop, he]

private theorem run_join (P : Prog C Γ Γ₁) (Q : Prog C Γ₁ Γ₂) (σ : State C Γ) :
    (P.join Q).run σ = P.run σ >>= fun o => (Q.run o.st).map (Out.cat o) := by
  rw [DeferredSource.join_run]
  simp only [TRun.seq, Prog.run]
  cases P.runR σ <;> rfl

private theorem unset_run (i : Idx Γ (.val .bool)) (b : Bool) (σ : State C Γ) :
    ((one (set i b)).run σ).map (Out.drop (one (set (C := C) i b)).ext) =
      .ok ⟨σ.setLocal (t := .val .bool) i b, List.prefix_refl _⟩ := rfl

section Turn

variable (f : Flags Γ) (body : Prog C (loopCtx Γ) Γ₁) (pre : Prog C Γ₁ Γ₂) (c : Val C Γ₂ .bool)

/-- The state after the body with `continue` reset. -/
abbrev resume (hb : Ext (loopCtx Γ) Γ₁) (τ : State C Γ₁) : State C Γ₁ :=
  τ.setLocal (t := .val .bool) ((Idx.here.there : Idx (loopCtx Γ) (.val .bool)).ext hb) false

/-- `resume` past the body's locals: `continue` reset in what is left. -/
theorem resume_drop (hb : Ext (loopCtx Γ) Γ₁) (τ : State C Γ₁) :
    (resume hb τ).drop hb = (τ.drop hb).setLocal (t := .val .bool) (.there .here) false :=
  drop_setLocal _ hb τ _

/-- An iteration pushes the body's locals only. -/
theorem iter_ext : (iter f body pre c).ext = body.ext := by
  rw [iter, DeferredSource.join_ext]
  rfl

/-- The condition part run in its scope: the prefix, then `go := c`. -/
theorem cond_run (hb : Ext (loopCtx Γ) Γ₁) (τ : State C Γ₁) :
    ((cond hb pre c).run τ).map (Out.drop (cond hb pre c).ext) = (do
      let o ← pre.run τ
      let w ← c.evalT o.st
      pure ⟨(o.st.drop pre.ext).setLocal (t := .val .bool) (go.ext hb) w, o.ext⟩) := by
  have hx : (cond hb pre c).ext = pre.ext := by
    rw [cond, DeferredSource.join_ext]
    rfl
  rw [hx, cond, run_join]
  cases pre.run τ with
  | error => rfl
  | ok o =>
    show Except.map _ (Except.map _ (Prog.run o.st _)) = _
    rw [run_one]
    show Except.map _ (Except.map _ (TRun.assignLocal _ c o.st)) = _
    simp only [TRun.assignLocal, bind, Except.bind]
    cases c.evalT o.st with
    | error => rfl
    | ok w =>
      show Except.ok (Out.mk ((o.st.setLocal (t := .val .bool) _ w).drop pre.ext) _) = _
      simp only [drop_setLocal]
      rfl

/-- **The run of an iteration**: the body, then `continue := false`; if
`goOn` holds, the prefix and `go := c`, else `go := false`; the locals of the
prefix and the body popped. -/
theorem turn_run (τ : State C (loopCtx Γ)) :
    turn (iter f body pre c) τ = (do
      let o ← body.run τ
      let v ← (goes f body.ext).evalT (resume body.ext o.st)
      if boolT v then do
        let o' ← pre.run (resume body.ext o.st)
        let w ← c.evalT o'.st
        pure ⟨((o'.st.drop pre.ext).drop body.ext).setLocal (t := .val .bool) go w,
          o.ext.trans o'.ext⟩
      else
        pure ⟨((resume body.ext o.st).drop body.ext).setLocal (t := .val .bool) go false, o.ext⟩) := by
  rw [turn, iter_ext, iter, run_join]
  cases body.run τ with
  | error => rfl
  | ok o =>
    show Except.map _ (Except.map (Out.cat o) (Prog.run o.st _)) = _
    rw [rest, Prog.run_cons_ok (σ := o.st) (o := ⟨resume body.ext o.st, List.prefix_refl _⟩) rfl,
      run_one]
    show Except.map _ (Except.map _ (Except.map _ (TRun.ite (goes f body.ext) _ _ _ _ _))) = _
    rw [TRun.ite_eval]
    simp only [bind, Except.bind]
    cases (goes f body.ext).evalT (resume body.ext o.st) with
    | error => rfl
    | ok v =>
      cases v with
      | false =>
        dsimp only
        rw [if_neg Bool.false_ne_true]
        erw [unset_run]
        simp only [Except.map, Out.drop, Out.cat, drop_setLocal]
        rfl
      | true =>
        dsimp only
        rw [if_pos rfl]
        erw [cond_run]
        simp only [bind, Except.bind]
        cases pre.run (resume body.ext o.st) with
        | error => rfl
        | ok o' =>
          dsimp only
          cases c.evalT o'.st with
          | error => rfl
          | ok w =>
            simp only [Except.map, pure, Except.pure, Out.drop, Out.cat, drop_setLocal]

variable {f body pre c} {τ : State C (loopCtx Γ)}

/-- The body halts: so does the iteration. -/
theorem turn_body_error {e : THalt} (h : body.run τ = .error e) :
    turn (iter f body pre c) τ = .error e := by
  rw [turn_run, h]
  rfl

variable {o : Out C τ.H Γ₁}

/-- `goOn` fails after the body: `go` is unset, neither the prefix nor the
condition is run. -/
theorem turn_stop (h : body.run τ = .ok o)
    (hg : (goes f body.ext).evalT (resume body.ext o.st) = .ok false) :
    turn (iter f body pre c) τ =
      .ok ⟨((resume body.ext o.st).drop body.ext).setLocal (t := .val .bool) go false, o.ext⟩ := by
  rw [turn_run, h]
  simp only [bind, Except.bind, hg]
  rfl

/-- `goOn` holds after the body and the prefix halts: so does the iteration. -/
theorem turn_pre_error {e : THalt} (h : body.run τ = .ok o)
    (hg : (goes f body.ext).evalT (resume body.ext o.st) = .ok true)
    (hp : pre.run (resume body.ext o.st) = .error e) :
    turn (iter f body pre c) τ = .error e := by
  rw [turn_run, h]
  simp only [bind, Except.bind, hg, hp]
  rfl

variable {o' : Out C (resume body.ext o.st).H Γ₂}

/-- `goOn` holds after the body and the condition halts after the prefix: so
does the iteration. -/
theorem turn_cond_error {e : THalt} (h : body.run τ = .ok o)
    (hg : (goes f body.ext).evalT (resume body.ext o.st) = .ok true)
    (hp : pre.run (resume body.ext o.st) = .ok o') (hc : c.evalT o'.st = .error e) :
    turn (iter f body pre c) τ = .error e := by
  rw [turn_run, h]
  simp only [bind, Except.bind, hg, hp, hc]
  rfl

/-- `goOn` holds after the body: the prefix runs and `go` is the condition's
value. -/
theorem turn_again {w : PrimTy.bool.Denote} (h : body.run τ = .ok o)
    (hg : (goes f body.ext).evalT (resume body.ext o.st) = .ok true)
    (hp : pre.run (resume body.ext o.st) = .ok o') (hc : c.evalT o'.st = .ok w) :
    turn (iter f body pre c) τ =
      .ok ⟨((o'.st.drop pre.ext).drop body.ext).setLocal (t := .val .bool) go w,
        o.ext.trans o'.ext⟩ := by
  rw [turn_run, h]
  simp only [bind, Except.bind, hg, hp, hc]
  rfl

end Turn

end Solidity.XLower.DoWhile

/-- info: 'Solidity.XLower.DoWhile.lower_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.lower_eq
/-- info: 'Solidity.XLower.DoWhile.lower_ok_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.lower_ok_iff
/-- info: 'Solidity.XLower.DoWhile.enter_flags' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.enter_flags
/-- info: 'Solidity.XLower.DoWhile.enter_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.enter_drop
/-- info: 'Solidity.XLower.DoWhile.block_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.block_run
/-- info: 'Solidity.XLower.DoWhile.lowered_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.lowered_run
/-- info: 'Solidity.XLower.DoWhile.block_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.block_ok
/-- info: 'Solidity.XLower.DoWhile.block_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.block_error_iff
/-- info: 'Solidity.XLower.DoWhile.iter_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.iter_ext
/-- info: 'Solidity.XLower.DoWhile.resume_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.resume_drop
/-- info: 'Solidity.XLower.DoWhile.cond_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.cond_run
/-- info: 'Solidity.XLower.DoWhile.turn_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.turn_run
/-- info: 'Solidity.XLower.DoWhile.turn_body_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.turn_body_error
/-- info: 'Solidity.XLower.DoWhile.turn_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.turn_stop
/-- info: 'Solidity.XLower.DoWhile.turn_pre_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.turn_pre_error
/-- info: 'Solidity.XLower.DoWhile.turn_cond_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.turn_cond_error
/-- info: 'Solidity.XLower.DoWhile.turn_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.DoWhile.turn_again
