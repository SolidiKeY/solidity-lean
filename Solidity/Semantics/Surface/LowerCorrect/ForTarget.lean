import Solidity.Semantics.DeferredSource
import Solidity.Semantics.Surface.Lower

/-!
# The lowered `for` loop: its shape and its run

Facts about the target of `XStmt.lower` on `XStmt.loop` alone; nothing here
runs the surface loop or relates the two.  The values of the conditions
`XLower.flag` and `XLower.goOn` are not computed here: they stay `evalT`
results or hypotheses.

* Shape: `XLower.brkIx`, `cntIx` (`go` is `Surface/Lower.lean`'s), `forGoOn`,
  `forRest` (a turn after its condition held), `forIter` (a turn), `forBlock`
  (the loop under its flags), `forLowered` (the iteration `XStmt.lower` builds
  around a lowered body), and the inversion `XStmt.lower_loop_iff`.
* The block: `XLower.forStart` (the state after the flags' declarations),
  `flagsExt` (the flags' scope), `forStart_flags`, `forStart_drop`, `forBlock_run`, and by outcome
  `forBlock_run_ok`, `forBlock_run_halt`, `forBlock_run_diverge`.
* A turn: `XLower.setFlag`, `forTurn` (the iteration run, its locals popped),
  `loopBody_forIter` (it is the body the block's `TLoop.run` iterates),
  `forRest_run`, `forTurn_run` (the equations with no hypothesis); by case
  `forTurn_done` (condition false), `forTurn_rest` (condition true),
  `forTurn_update` (body, update, `go`), `forTurn_skip` (body, no update, `go`
  cleared); by halt `forTurn_prefix_halt`, `forTurn_cond_halt`,
  `forTurn_body_halt`, `forTurn_update_halt`.
-/

namespace Solidity

variable {C : Contract}

namespace XLower

/-! ## Shape -/

section Shape

variable {Γ Γp Γb Γu : Ctx}

/-- The `break` flag in the loop context. -/
def brkIx : Idx (loopCtx Γ) (.val .bool) := Idx.here.there.there

/-- The `continue` flag in the loop context. -/
def cntIx : Idx (loopCtx Γ) (.val .bool) := Idx.here.there

/-- `¬return ∧ ¬break`, read past the prefix's and the body's locals. -/
def forGoOn (r : Idx Γ (.val .bool)) (hp : Ext (loopCtx Γ) Γp) (hb : Ext Γp Γb) : Val C Γb .bool :=
  goOn ((r.there.there.there.ext hp).ext hb) ((brkIx.ext hp).ext hb)

/-- A turn once its condition held: the body, `continue := false`, the update
if the loop goes on, then `go`. -/
def forRest (r : Idx Γ (.val .bool)) (hp : Ext (loopCtx Γ) Γp) (body : Prog C Γp Γb)
    (upd : Prog C Γb Γu) : Prog C Γp Γb :=
  Prog.join body
    (.cons (set ((cntIx.ext hp).ext body.ext) false)
      (.cons (.ite (forGoOn r hp body.ext) upd .nil)
        (one (.assignLocal ((go.ext hp).ext body.ext) (forGoOn r hp body.ext)))))

/-- A turn of the lowered loop: the prefix, `go := c`, and the rest if `go`. -/
def forIter (r : Idx Γ (.val .bool)) (pre : Prog C (loopCtx Γ) Γp) (c : Val C Γp .bool)
    (body : Prog C Γp Γb) (upd : Prog C Γb Γu) : Prog C (loopCtx Γ) Γp :=
  Prog.join pre (.cons (.assignLocal (go.ext pre.ext) c)
    (one (.ite (flag (go.ext pre.ext)) (forRest r pre.ext body upd) .nil)))

/-- The lowered loop: the three flags declared around one loop on `go`. -/
def forBlock (a : LoopAnn C (loopCtx Γ)) (iter : Prog C (loopCtx Γ) Γp) : Stmt C Γ Γ :=
  .block (declFlags (one (.loop a (flag go) iter)))

end Shape

/-- **The lowered iteration** of `.loop a pre c body u` around any lowered
body `body'`: `pre`, `c` and `u` weakened to where they run. -/
def forLowered {Γ Γt Γc Γu Γb : Ctx} (th : Thin Γ Γt) (f : Flags Γt) (pre : Prog C Γ Γc)
    (c : Val C Γc .bool) (u : Prog C Γ Γu) (body' : Prog C (pre.wk (past th)).1 Γb) :
    Prog C (loopCtx Γt) (pre.wk (past th)).1 :=
  forIter f.ret (pre.wk (past th)).2.2 (c.wk (pre.wk (past th)).2.1) body'
    (u.wk ((past th).trans (Thin.ofExt ((pre.wk (past th)).2.2.ext.trans body'.ext)))).2.2

end XLower

open XLower in
/-- **The loop lowering inverted**: it succeeds exactly when the body lowers,
under the prefix's locals and the new flags, and gives the flags' block around
one loop on `go`; the context and the thinning stay, and it may set a flag. -/
theorem XStmt.lower_loop_iff {Γ Γt Γc Γ₁ Γu : Ctx} (th : Thin Γ Γt) (f : Flags Γt)
    (a : LoopAnn C Γ) (pre : Prog C Γ Γc) (c : Val C Γc .bool) (body : XProg C Γ Γ₁)
    (u : Prog C Γ Γu) (r : (Γt' : Ctx) × Thin Γ Γt' × Prog C Γt Γt' × Bool) :
    XStmt.lower th f (.loop a pre c body u) = .ok r ↔
      ∃ (Γb : Ctx) (body' : Prog C (pre.wk (past th)).1 Γb),
        body.lower ((past th).trans (Thin.ofExt (pre.wk (past th)).2.2.ext))
            ((inner f).ext (pre.wk (past th)).2.2.ext) = .ok ⟨Γb, body'⟩ ∧
          r = ⟨Γt, th, one (forBlock (a.wk (past th)) (forLowered th f pre c u body')), true⟩ := by
  rw [XStmt.lower]
  dsimp only
  cases body.lower ((past th).trans (Thin.ofExt (pre.wk (past th)).2.2.ext))
      ((inner f).ext (pre.wk (past th)).2.2.ext) with
  | error e =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, h, _⟩; cases h
  | ok b =>
    constructor
    · intro h; cases h; exact ⟨b.1, b.2, rfl, rfl⟩
    · rintro ⟨_, _, h, rfl⟩; cases h; rfl

namespace XLower

/-! ## The block's run -/

section Block

variable {Γ Γp : Ctx}

/-- `σ` with the three flags declared: `break` and `continue` unset, `go` set. -/
def forStart (σ : State C Γ) : State C (loopCtx Γ) :=
  ((σ.push (t := .val .bool) false).push (t := .val .bool) false).push (t := .val .bool) true

/-- The scope of the three flags. -/
def flagsExt : Ext Γ (loopCtx Γ) := .push (.push (.push .refl))

/-- The values of the declared flags. -/
theorem forStart_flags (σ : State C Γ) :
    TEnv.get brkIx (forStart σ).env = false ∧ TEnv.get cntIx (forStart σ).env = false ∧
      TEnv.get go (forStart σ).env = true := ⟨rfl, rfl, rfl⟩

/-- The declarations change nothing else. -/
theorem forStart_drop (σ : State C Γ) : (forStart σ).drop flagsExt = σ := rfl

/-- **The lowered loop runs as `TLoop.run`** on its iteration from the declared
flags, tested by `go`; the flags are popped at the end. -/
theorem forBlock_run (a : LoopAnn C (loopCtx Γ)) (iter : Prog C (loopCtx Γ) Γp) (σ : State C Γ) :
    (forBlock a iter).run σ =
      (TLoop.run (TRun.loopBody iter.ext iter.runR σ.H) (fun o => (flag go).evalT o.st)
        ⟨forStart σ, List.prefix_refl _⟩).map (Out.drop flagsExt) := by
  change (TRun.seq _ (TRun.seq _ (TRun.seq _ (TRun.seq
    (TRun.loop (flag go) iter.ext iter.runR) TRun.nil))) σ).map (Out.drop flagsExt) = _
  have h : TRun.loop (flag go) iter.ext iter.runR (forStart σ) =
      TLoop.run (TRun.loopBody iter.ext iter.runR σ.H) (fun o => (flag go).evalT o.st)
        ⟨forStart σ, List.prefix_refl _⟩ := TRun.loop_eq ..
  rw [← h]
  change ((((TRun.seq (TRun.loop (flag go) iter.ext iter.runR) TRun.nil (forStart σ)).map _).map
    _).map _).map _ = _
  simp only [TRun.seq]
  cases TRun.loop (flag go) iter.ext iter.runR (forStart σ) <;> rfl

/-- A loop that ends leaves its state with the flags popped. -/
theorem forBlock_run_ok {a : LoopAnn C (loopCtx Γ)} {iter : Prog C (loopCtx Γ) Γp}
    {σ : State C Γ} {o : Out C σ.H (loopCtx Γ)}
    (h : TLoop.run (TRun.loopBody iter.ext iter.runR σ.H) (fun o => (flag go).evalT o.st)
      ⟨forStart σ, List.prefix_refl _⟩ = .ok o) :
    (forBlock a iter).run σ = .ok (Out.drop flagsExt o) := by
  rw [forBlock_run, h]; rfl

/-- A loop that halts, or diverges (`THalt.diverge`), halts the block alike. -/
theorem forBlock_run_halt {a : LoopAnn C (loopCtx Γ)} {iter : Prog C (loopCtx Γ) Γp}
    {σ : State C Γ} {e : THalt}
    (h : TLoop.run (TRun.loopBody iter.ext iter.runR σ.H) (fun o => (flag go).evalT o.st)
      ⟨forStart σ, List.prefix_refl _⟩ = .error e) :
    (forBlock a iter).run σ = .error e := by
  rw [forBlock_run, h]; rfl

/-- A loop never done after any number of turns makes the block diverge. -/
theorem forBlock_run_diverge {a : LoopAnn C (loopCtx Γ)} {iter : Prog C (loopCtx Γ) Γp}
    {σ : State C Γ}
    (h : ∀ r n, TLoop.iterN (TRun.loopBody iter.ext iter.runR σ.H)
      (fun o => (flag go).evalT o.st) n ⟨forStart σ, List.prefix_refl _⟩ ≠ .inr r) :
    (forBlock a iter).run σ = .error .diverge :=
  forBlock_run_halt (dif_neg fun ⟨r, n, hr⟩ => h r n hr)

end Block

/-! ## One turn -/

section Turn

variable {Γ Γp Γb Γu : Ctx}

/-- An outcome with the flag at `i` set to `b`. -/
def setFlag {H : HTy} {Δ : Ctx} (i : Idx Δ (.val .bool)) (b : Bool) (o : Out C H Δ) : Out C H Δ :=
  ⟨o.st.setLocal i b, o.ext⟩

/-- One iteration run from `σ`, its locals popped. -/
def forTurn (r : Idx Γ (.val .bool)) (pre : Prog C (loopCtx Γ) Γp) (c : Val C Γp .bool)
    (body : Prog C Γp Γb) (upd : Prog C Γb Γu) (σ : State C (loopCtx Γ)) :
    TRes (Out C σ.H (loopCtx Γ)) :=
  ((forIter r pre c body upd).run σ).map (Out.drop (forIter r pre c body upd).ext)

/-- The body the block's `TLoop.run` iterates is a turn, over the heap grown
so far. -/
theorem loopBody_forIter (r : Idx Γ (.val .bool)) (pre : Prog C (loopCtx Γ) Γp)
    (c : Val C Γp .bool) (body : Prog C Γp Γb) (upd : Prog C Γb Γu) {H : HTy}
    (o : Out C H (loopCtx Γ)) :
    TRun.loopBody (forIter r pre c body upd).ext (forIter r pre c body upd).runR H o =
      (forTurn r pre c body upd o.st).map (Out.cat o) := by
  simp only [TRun.loopBody, forTurn, Prog.run]
  cases (forIter r pre c body upd).runR o.st <;> rfl

/-- **The run after the condition held**, the body's locals popped: the body,
`continue := false`, the update in its scope if the loop goes on, then `go`. -/
theorem forRest_run (r : Idx Γ (.val .bool)) (hp : Ext (loopCtx Γ) Γp) (body : Prog C Γp Γb)
    (upd : Prog C Γb Γu) (σ : State C Γp) :
    ((forRest r hp body upd).run σ).map (Out.drop (forRest r hp body upd).ext) = (do
      let b ← (body.run σ).map (setFlag ((cntIx.ext hp).ext body.ext) false)
      let g ← (forGoOn r hp body.ext).evalT b.st
      let w ← if boolT g then (upd.run b.st).map fun o => Out.drop upd.ext (b.cat o) else pure b
      let g' ← (forGoOn r hp body.ext).evalT w.st
      pure (Out.drop body.ext (setFlag ((go.ext hp).ext body.ext) (boolT g') w))) := by
  have hx : (forRest r hp body upd).ext = body.ext := DeferredSource.join_ext _ _
  rw [hx, forRest, DeferredSource.join_run]
  simp only [TRun.seq, Prog.run]
  cases body.runR σ with
  | error e => rfl
  | ok b =>
    change ((TRun.seq (TRun.assignLocal ((cntIx.ext hp).ext body.ext) (.simple (.bool false)))
      (TRun.seq (TRun.ite (forGoOn r hp body.ext) upd.ext upd.runR .refl TRun.nil)
        (TRun.seq (TRun.assignLocal ((go.ext hp).ext body.ext) (forGoOn r hp body.ext))
          TRun.nil)) b.st).map _).map _ = ((forGoOn r hp body.ext).evalT
        (b.st.setLocal ((cntIx.ext hp).ext body.ext) false) >>= _)
    have h0 : TRun.assignLocal ((cntIx.ext hp).ext body.ext) (.simple (.bool false)) b.st =
        .ok ⟨b.st.setLocal ((cntIx.ext hp).ext body.ext) false, List.prefix_refl _⟩ := rfl
    simp only [TRun.seq, TRun.ite_eval, h0]
    cases (forGoOn r hp body.ext).evalT
        (b.st.setLocal ((cntIx.ext hp).ext body.ext) false) with
    | error e => rfl
    | ok g =>
      cases g with
      | false =>
        change Except.map _ (Except.map _ (Except.map _ (Except.map _
          (TRun.seq (TRun.assignLocal ((go.ext hp).ext body.ext) (forGoOn r hp body.ext)) TRun.nil
            (b.st.setLocal ((cntIx.ext hp).ext body.ext) false))))) =
          ((forGoOn r hp body.ext).evalT
            (b.st.setLocal ((cntIx.ext hp).ext body.ext) false) >>= _)
        simp only [TRun.seq, TRun.assignLocal]
        cases (forGoOn r hp body.ext).evalT
          (b.st.setLocal ((cntIx.ext hp).ext body.ext) false) <;> rfl
      | true =>
        change _ = (Except.map _ (upd.runR
          (b.st.setLocal ((cntIx.ext hp).ext body.ext) false)) >>= _)
        dsimp only
        cases upd.runR (b.st.setLocal ((cntIx.ext hp).ext body.ext) false) with
        | error e => rfl
        | ok w =>
          change Except.map _ (Except.map _ (Except.map _ (Except.map _
            (TRun.seq (TRun.assignLocal ((go.ext hp).ext body.ext) (forGoOn r hp body.ext)) TRun.nil
              (w.st.drop upd.ext))))) =
            ((forGoOn r hp body.ext).evalT (w.st.drop upd.ext) >>= _)
          simp only [TRun.seq, TRun.assignLocal]
          cases (forGoOn r hp body.ext).evalT (w.st.drop upd.ext) <;> rfl

/-- **The run of one turn**: the prefix, `go := c`, and the rest if `c` held;
the prefix's locals popped. -/
theorem forTurn_run (r : Idx Γ (.val .bool)) (pre : Prog C (loopCtx Γ) Γp) (c : Val C Γp .bool)
    (body : Prog C Γp Γb) (upd : Prog C Γb Γu) (σ : State C (loopCtx Γ)) :
    forTurn r pre c body upd σ = (do
      let p ← pre.run σ
      let v ← c.evalT p.st
      let p' := setFlag (go.ext pre.ext) (boolT v) p
      if boolT v then
        (((forRest r pre.ext body upd).run p'.st).map
          (Out.drop (forRest r pre.ext body upd).ext)).map fun o => Out.drop pre.ext (p'.cat o)
      else pure (Out.drop pre.ext p')) := by
  have hx : (forIter r pre c body upd).ext = pre.ext := DeferredSource.join_ext _ _
  rw [forTurn, hx, forIter, DeferredSource.join_run]
  simp only [TRun.seq, Prog.run]
  cases pre.runR σ with
  | error e => rfl
  | ok p =>
    change Except.map _ (Except.map _ (TRun.seq (TRun.assignLocal (go.ext pre.ext) c)
      (TRun.seq (TRun.ite (flag (go.ext pre.ext)) (forRest r pre.ext body upd).ext
        (forRest r pre.ext body upd).runR .refl TRun.nil) TRun.nil) p.st)) = (c.evalT p.st >>= _)
    simp only [TRun.seq, TRun.assignLocal, TRun.ite_eval]
    cases c.evalT p.st with
    | error e => rfl
    | ok v =>
      have hv : (flag (go.ext pre.ext)).evalT (p.st.setLocal (go.ext pre.ext) v) = .ok v :=
        congrArg Except.ok (TEnv.get_set (go.ext pre.ext) v p.st.env)
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [hv]
      cases v with
      | false => rfl
      | true =>
        change _ = Except.map _ (Except.map _ ((forRest r pre.ext body upd).runR
          (p.st.setLocal (go.ext pre.ext) true)))
        dsimp only
        cases (forRest r pre.ext body upd).runR (p.st.setLocal (go.ext pre.ext) true) <;> rfl

section Cases

variable {r : Idx Γ (.val .bool)} {pre : Prog C (loopCtx Γ) Γp} {c : Val C Γp .bool}
  {body : Prog C Γp Γb} {upd : Prog C Γb Γu} {σ : State C (loopCtx Γ)} {p : Out C σ.H Γp}
  {e : THalt}

/-- **The prefix halts**: so does the turn. -/
theorem forTurn_prefix_halt (hp : pre.run σ = .error e) :
    forTurn r pre c body upd σ = .error e := by
  rw [forTurn_run, hp]; rfl

/-- **The condition halts** after the prefix: so does the turn. -/
theorem forTurn_cond_halt (hp : pre.run σ = .ok p) (hc : c.evalT p.st = .error e) :
    forTurn r pre c body upd σ = .error e := by
  rw [forTurn_run, hp]; simp only [ok_bind, hc]; rfl

/-- **The condition is false**: the turn ends there, `go` cleared and the
prefix's locals popped. -/
theorem forTurn_done (hp : pre.run σ = .ok p) (hc : c.evalT p.st = .ok false) :
    forTurn r pre c body upd σ = .ok (Out.drop pre.ext (setFlag (go.ext pre.ext) false p)) := by
  rw [forTurn_run, hp]; simp only [ok_bind, hc]; rfl

/-- **The condition is true**: the turn is the rest from `go` set, over the
heap the prefix grew. -/
theorem forTurn_rest (hp : pre.run σ = .ok p) (hc : c.evalT p.st = .ok true) :
    forTurn r pre c body upd σ =
      (((forRest r pre.ext body upd).run (setFlag (go.ext pre.ext) true p).st).map
          (Out.drop (forRest r pre.ext body upd).ext)).map
        fun o => Out.drop pre.ext ((setFlag (go.ext pre.ext) true p).cat o) := by
  rw [forTurn_run, hp]; simp only [ok_bind, hc]; rfl

/-- **The body halts**: so does the turn. -/
theorem forTurn_body_halt (hp : pre.run σ = .ok p) (hc : c.evalT p.st = .ok true)
    (hb : body.run (setFlag (go.ext pre.ext) true p).st = .error e) :
    forTurn r pre c body upd σ = .error e := by
  rw [forTurn_rest hp hc, forRest_run, hb]; rfl

variable {b : Out C (setFlag (go.ext pre.ext) true p).st.H Γb}

/-- **The update halts**, run after `continue := false` as the loop goes on:
so does the turn. -/
theorem forTurn_update_halt (hp : pre.run σ = .ok p) (hc : c.evalT p.st = .ok true)
    (hb : body.run (setFlag (go.ext pre.ext) true p).st = .ok b)
    (hg : (forGoOn r pre.ext body.ext).evalT
      (setFlag ((cntIx.ext pre.ext).ext body.ext) false b).st = .ok true)
    (hu : upd.run (setFlag ((cntIx.ext pre.ext).ext body.ext) false b).st = .error e) :
    forTurn r pre c body upd σ = .error e := by
  rw [forTurn_rest hp hc, forRest_run, hb]
  simp only [Except.map, ok_bind, hg, hu]
  rfl

/-- **The update runs**: the loop goes on after the body, so the update runs in
its own scope after `continue := false`, and `go` takes the flags' value there;
the locals of the update, the body and the prefix are popped. -/
theorem forTurn_update {w : Out C (setFlag ((cntIx.ext pre.ext).ext body.ext) false b).st.H Γu}
    {g : Bool} (hp : pre.run σ = .ok p) (hc : c.evalT p.st = .ok true)
    (hb : body.run (setFlag (go.ext pre.ext) true p).st = .ok b)
    (hg : (forGoOn r pre.ext body.ext).evalT
      (setFlag ((cntIx.ext pre.ext).ext body.ext) false b).st = .ok true)
    (hu : upd.run (setFlag ((cntIx.ext pre.ext).ext body.ext) false b).st = .ok w)
    (hg' : (forGoOn r pre.ext body.ext).evalT (w.st.drop upd.ext) = .ok g) :
    forTurn r pre c body upd σ =
      .ok (Out.drop pre.ext ((setFlag (go.ext pre.ext) true p).cat
        (Out.drop body.ext (setFlag ((go.ext pre.ext).ext body.ext) g
          (Out.drop upd.ext ((setFlag ((cntIx.ext pre.ext).ext body.ext) false b).cat w)))))) := by
  rw [forTurn_rest hp hc, forRest_run, hb]
  simp only [Except.map, ok_bind, hg, hu]
  change ((forGoOn r pre.ext body.ext).evalT (w.st.drop upd.ext) >>= _).map _ = _
  rw [hg']; rfl

/-- **The update is skipped**: `goOn` is false after the body, so `go` is
cleared; the locals of the body and the prefix are popped. -/
theorem forTurn_skip (hp : pre.run σ = .ok p) (hc : c.evalT p.st = .ok true)
    (hb : body.run (setFlag (go.ext pre.ext) true p).st = .ok b)
    (hg : (forGoOn r pre.ext body.ext).evalT
      (setFlag ((cntIx.ext pre.ext).ext body.ext) false b).st = .ok false) :
    forTurn r pre c body upd σ =
      .ok (Out.drop pre.ext ((setFlag (go.ext pre.ext) true p).cat
        (Out.drop body.ext (setFlag ((go.ext pre.ext).ext body.ext) false
          (setFlag ((cntIx.ext pre.ext).ext body.ext) false b))))) := by
  rw [forTurn_rest hp hc, forRest_run, hb]
  simp only [Except.map, ok_bind, hg]
  change ((forGoOn r pre.ext body.ext).evalT
    (setFlag ((cntIx.ext pre.ext).ext body.ext) false b).st >>= _).map _ = _
  rw [hg]; rfl

end Cases

end Turn
end XLower

/-! ## Axioms -/

/-- info: 'Solidity.XStmt.lower_loop_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms XStmt.lower_loop_iff

/-- info: 'Solidity.XLower.forBlock_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forBlock_run

/-- info: 'Solidity.XLower.forBlock_run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forBlock_run_ok

/-- info: 'Solidity.XLower.forBlock_run_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forBlock_run_halt

/-- info: 'Solidity.XLower.forBlock_run_diverge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forBlock_run_diverge

/-- info: 'Solidity.XLower.loopBody_forIter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.loopBody_forIter

/-- info: 'Solidity.XLower.forRest_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forRest_run

/-- info: 'Solidity.XLower.forTurn_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forTurn_run

/-- info: 'Solidity.XLower.forTurn_prefix_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forTurn_prefix_halt

/-- info: 'Solidity.XLower.forTurn_cond_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forTurn_cond_halt

/-- info: 'Solidity.XLower.forTurn_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forTurn_done

/-- info: 'Solidity.XLower.forTurn_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forTurn_rest

/-- info: 'Solidity.XLower.forTurn_body_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forTurn_body_halt

/-- info: 'Solidity.XLower.forTurn_update_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forTurn_update_halt

/-- info: 'Solidity.XLower.forTurn_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forTurn_update

/-- info: 'Solidity.XLower.forTurn_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XLower.forTurn_skip

end Solidity
