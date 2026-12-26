import Solidity.Semantics.Surface.LowerCorrect.Flags.Hidden
import Solidity.Semantics.Surface.LowerCorrect.ForTarget

/-!
# One turn of the lowered `for` loop: its state and its flags

What a turn of `XLower.forLowered` does to the thinned state, to the loop's
flags and to every other hidden Boolean local, around **any** lowered body
`body'`: its outcome is a hypothesis.  The surface loop is not run here and no
state relation is defined.  `XLower.forStep` is the body that
`XLower.forBlock_run` iterates, so the results on it (`forStep_*`, but
`forStep_enter`) carry the heap grown since the loop's start.

* Prefix and condition: `forPre_run` (as the source's, halts included, hidden
  locals left), `forPre_go` (`go` set after them: where the body starts), and
  the body's start read from the source's prefix, `forStep_enter`.
* The turn ends there: `forStep_pre_halt`, `forStep_cond_halt`,
  `forStep_done` (condition false).
* After the body: `forGoOn_body`, `forGoOn_update` (the conditions
  `forTurn_update` and `forTurn_skip` ask for), over `forReset_get` and
  `forUpdate_get`; the end state `forBody_thin`, `forEnd_thin`, `forEnd_get`; `forStep_body_halt`,
  `forStep_update_halt`, `forStep_update` (neither flag set), `forStep_skip`
  (`break` or `return` set).
* The start: `forStart_thin`.  The loop's test: `LoopFlags.cond`.
-/

namespace Solidity

variable {C : Contract}

namespace XLower

variable {Γ Γt Γc Γu Γb : Ctx} {H : HTy}

/-- The values of a loop's four flags, `break`, `continue`, `return` and `go`. -/
structure LoopFlags (f : Flags Γt) (e : TEnv C H (loopCtx Γt)) (b k r g : Bool) : Prop where
  brk : TEnv.get brkIx e = b
  cnt : TEnv.get cntIx e = k
  ret : TEnv.get (inner f).ret e = r
  go : TEnv.get go e = g

/-- The loop's condition is the value of `go`. -/
theorem LoopFlags.cond {f : Flags Γt} {o : Out C H (loopCtx Γt)} {b k r g : Bool}
    (h : LoopFlags f o.st.env b k r g) : (flag XLower.go).evalT o.st = .ok g :=
  (flag_eval _ _).trans (congrArg Except.ok h.go)

/-- Where a loop's body runs: past the flags and the prefix's locals. -/
abbrev bodyThin (th : Thin Γ Γt) (pre : Prog C Γ Γc) : Thin Γ (pre.wk (past th)).1 :=
  (past th).trans (Thin.ofExt (pre.wk (past th)).2.2.ext)

/-- One turn over the heap grown so far: what `forBlock_run` iterates. -/
abbrev forStep (th : Thin Γ Γt) (f : Flags Γt) (pre : Prog C Γ Γc) (c : Val C Γc .bool)
    (u : Prog C Γ Γu) (body' : Prog C (pre.wk (past th)).1 Γb) (o : Out C H (loopCtx Γt)) :
    TRes (Out C H (loopCtx Γt)) :=
  TRun.loopBody (forLowered th f pre c u body').ext (forLowered th f pre c u body').runR H o

/-! ## The start -/

/-- **The declared flags**: `go` set, `break` and `continue` clear, `return`
as before; the thinned state is the one before the loop, and so is every
Boolean local below the flags. -/
theorem forStart_thin (th : Thin Γ Γt) (f : Flags Γt) (σ : State C Γt) :
    (forStart σ).thin (past th) = σ.thin th ∧
      LoopFlags f (forStart σ).env false false (TEnv.get f.ret σ.env) true ∧
      ∀ i : Idx Γt (.val .bool),
        TEnv.get i.there.there.there (forStart σ).env = TEnv.get i σ.env :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩

section Turn

variable {th : Thin Γ Γt} {f : Flags Γt} {pre : Prog C Γ Γc} {c : Val C Γc .bool}
  {u : Prog C Γ Γu} {body' : Prog C (pre.wk (past th)).1 Γb} {o : Out C H (loopCtx Γt)}
  {e : THalt}

/-- The `break` flag is hidden from the source. -/
theorem brk_drops (th : Thin Γ Γt) : (past th).Drops (brkIx (Γ := Γt)) :=
  (Thin.Drops.here th).drop.drop

/-! ## The prefix and the condition -/

/-- **The weakened prefix and condition run as the source's** from the thinned
state, halts included; no hidden Boolean local changes. -/
theorem forPre_run (th : Thin Γ Γt) (pre : Prog C Γ Γc) (c : Val C Γc .bool)
    (σ : State C (loopCtx Γt)) :
    ((pre.wk (past th)).2.2.run σ).map (Out.thin (pre.wk (past th)).2.1) =
        pre.run (σ.thin (past th)) ∧
      ∀ p, (pre.wk (past th)).2.2.run σ = .ok p →
        (c.wk (pre.wk (past th)).2.1).evalT p.st =
            c.evalT (p.thin (pre.wk (past th)).2.1).st ∧
          ∀ j : Idx (loopCtx Γt) (.val .bool), (past th).Drops j →
            TEnv.get (j.ext (pre.wk (past th)).2.2.ext) p.st.env = TEnv.get j σ.env :=
  ⟨(Prog.run_thin pre (past th) σ).1, fun p hp => ⟨Val.evalT_of_thin rfl c, fun _ hj =>
    ((Prog.run_thin pre (past th) σ).2 p hp).get_bool (Prog.wk_over pre (past th)) hj⟩⟩

/-- **Setting `go` after the prefix** leaves the thinned state, also where the
body starts, and every other Boolean local of the loop's context. -/
theorem forPre_go (th : Thin Γ Γt) (pre : Prog C Γ Γc) (g : Bool)
    (p : Out C H (pre.wk (past th)).1) :
    let s := setFlag (go.ext (pre.wk (past th)).2.2.ext) g p
    s.thin (pre.wk (past th)).2.1 = p.thin (pre.wk (past th)).2.1 ∧
      s.thin (bodyThin th pre) = Out.drop pre.ext (p.thin (pre.wk (past th)).2.1) ∧
      TEnv.get (go.ext (pre.wk (past th)).2.2.ext) s.st.env = g ∧
      ∀ j : Idx (loopCtx Γt) (.val .bool), j ≠ go →
        TEnv.get (j.ext (pre.wk (past th)).2.2.ext) s.st.env =
          TEnv.get (j.ext (pre.wk (past th)).2.2.ext) p.st.env := by
  intro s
  have ho := Prog.wk_over pre (past th)
  have hd : (pre.wk (past th)).2.1.Drops (go.ext (pre.wk (past th)).2.2.ext) :=
    (Thin.Drops.here _).over ho
  have hs := set_thin hd g p.st
  have h₁ : s.thin (pre.wk (past th)).2.1 = p.thin (pre.wk (past th)).2.1 :=
    by simp only [Out.thin, s, setFlag, hs.1]
  refine ⟨h₁, ?_, hs.2.1, fun j hj => hs.2.2 _ (ext_ne hj _)⟩
  rw [← h₁, ← Out.thin_drop ho]
  simp only [Out.thin, Out.drop, State.thin_trans_ofExt]

/-- **The turn's start read from the source's**: where the source's prefix
ends, so does the target's, in a state that thins to the source's; with `go`
set there, the body starts from the source's state, the prefix's locals popped,
and every other hidden Boolean local is as before. -/
theorem forStep_enter {p₀ : Out C (o.thin (past th)).st.H Γc}
    (hp : pre.run (o.thin (past th)).st = .ok p₀) :
    ∃ p : Out C o.st.H (pre.wk (past th)).1, (pre.wk (past th)).2.2.run o.st = .ok p ∧
      p.thin (pre.wk (past th)).2.1 = p₀ ∧
      (setFlag (go.ext (pre.wk (past th)).2.2.ext) true p).thin (bodyThin th pre) =
        Out.drop pre.ext p₀ ∧
      TEnv.get (go.ext (pre.wk (past th)).2.2.ext)
        (setFlag (go.ext (pre.wk (past th)).2.2.ext) true p).st.env = true ∧
      ∀ j : Idx (loopCtx Γt) (.val .bool), (past th).Drops j → j ≠ go →
        TEnv.get (j.ext (pre.wk (past th)).2.2.ext)
          (setFlag (go.ext (pre.wk (past th)).2.2.ext) true p).st.env = TEnv.get j o.st.env := by
  have hr := Prog.run_thin pre (past th) o.st
  obtain ⟨p, ht, h₀⟩ := tmap_ok_inv (hr.1.trans hp)
  have hg := forPre_go th pre true p
  exact ⟨p, ht, h₀, h₀ ▸ hg.2.1, hg.2.2.1, fun j hj hne => (hg.2.2.2 j hne).trans
    ((hr.2 p ht).get_bool (Prog.wk_over pre (past th)) hj)⟩

/-- A turn's outcome on `forTurn`, carried over the heap grown before it. -/
theorem forStep_eq {r : TRes (Out C o.st.H (loopCtx Γt))}
    (h : forTurn f.ret (pre.wk (past th)).2.2 (c.wk (pre.wk (past th)).2.1) body'
      (u.wk ((past th).trans (Thin.ofExt
        ((pre.wk (past th)).2.2.ext.trans body'.ext)))).2.2 o.st = r) :
    forStep th f pre c u body' o = r.map (Out.cat o) :=
  (loopBody_forIter ..).trans (congrArg _ h)

/-- **The source's prefix halts**: so does the turn. -/
theorem forStep_pre_halt (hp : pre.run (o.thin (past th)).st = .error e) :
    forStep th f pre c u body' o = .error e :=
  forStep_eq (forTurn_prefix_halt ((Out.map_thin_error _).1
    ((forPre_run th pre c o.st).1.trans hp)))

/-- **The source's condition halts**: so does the turn. -/
theorem forStep_cond_halt {p₀ : Out C (o.thin (past th)).st.H Γc}
    (hp : pre.run (o.thin (past th)).st = .ok p₀) (hc : c.evalT p₀.st = .error e) :
    forStep th f pre c u body' o = .error e := by
  obtain ⟨p, ht, rfl, -⟩ := forStep_enter hp
  exact forStep_eq (forTurn_cond_halt ht (((forPre_run th pre c o.st).2 p ht).1.trans hc))

/-- **The source's condition is false**: the turn ends with `go` cleared, the
source's state after the prefix with the prefix's locals popped, and every
other hidden Boolean local as before. -/
theorem forStep_done (hf : f.Hidden th) {b k r g : Bool} (hσ : LoopFlags f o.st.env b k r g)
    {p₀ : Out C (o.thin (past th)).st.H Γc}
    (hp : pre.run (o.thin (past th)).st = .ok p₀) (hc : c.evalT p₀.st = .ok false) :
    ∃ t, forStep th f pre c u body' o = .ok t ∧
      t.thin (past th) = Out.drop pre.ext ((o.thin (past th)).cat p₀) ∧
      LoopFlags f t.st.env b k r false ∧
      ∀ j : Idx (loopCtx Γt) (.val .bool), (past th).Drops j → j ≠ go →
        TEnv.get j t.st.env = TEnv.get j o.st.env := by
  obtain ⟨p, ht, rfl, -⟩ := forStep_enter hp
  have hr := (forPre_run th pre c o.st).2 p ht
  have hg := forPre_go th pre false p
  have hk : ∀ j : Idx (loopCtx Γt) (.val .bool), (past th).Drops j → j ≠ go →
      TEnv.get j ((setFlag (go.ext (pre.wk (past th)).2.2.ext) false p).drop
        (pre.wk (past th)).2.2.ext).st.env = TEnv.get j o.st.env := fun j hj hne =>
    (TEnv.get_ext_drop ..).symm.trans ((hg.2.2.2 j hne).trans (hr.2 j hj))
  refine ⟨_, forStep_eq (forTurn_done ht (hr.1.trans hc)), ?_, ⟨?_, ?_, ?_, ?_⟩, hk⟩
  · show (o.thin (past th)).cat (Out.thin (past th) (Out.drop _ _)) =
      (o.thin (past th)).cat (Out.drop pre.ext (p.thin (pre.wk (past th)).2.1))
    rw [Out.thin_drop (Prog.wk_over pre (past th)), hg.1]
  · exact (hk _ (brk_drops th) nofun).trans hσ.brk
  · exact (hk _ (Thin.Drops.here _).drop nofun).trans hσ.cnt
  · exact (hk _ (hf.inner.drops _ (Flags.ret_mem _)) nofun).trans hσ.ret
  · exact (TEnv.get_ext_drop ..).symm.trans hg.2.2.1

/-! ## After the body

`p` is the target's outcome of the prefix (`forStep_enter`), `b` that of the
body run with `go` set; `rv` and `bv` are the `return` and `break` flags at
the body's end, its locals popped. -/

section Body

variable {p : Out C o.st.H (pre.wk (past th)).1} {Γ₁ : Ctx} {hp : Ext (loopCtx Γt) Γ₁}
  {hb : Ext Γ₁ Γb} {rv bv : Bool}

/-- `forGoOn` holds where neither `return` nor `break` is set. -/
theorem forGoOn_eval {σ : State C Γb}
    (hr : TEnv.get (((inner f).ret.ext hp).ext hb) σ.env = rv)
    (hk : TEnv.get ((brkIx.ext hp).ext hb) σ.env = bv) :
    (forGoOn f.ret hp hb).evalT σ = .ok (!rv && !bv) := by
  subst hr hk
  exact goOn_eval ..

/-- `continue := false` after the body: every other Boolean local of the
loop's context is as the body left it. -/
theorem forReset_get (b : Out C H Γb) (j : Idx (loopCtx Γt) (.val .bool)) (hj : j ≠ cntIx) :
    TEnv.get ((j.ext hp).ext hb) (setFlag ((cntIx.ext hp).ext hb) false b).st.env =
      TEnv.get (j.ext hp) (b.drop hb).st.env :=
  ((get_set_flag ((cntIx.ext hp).ext hb) false b.st).2 _ (ext_ne (ext_ne hj _) _)).trans
    (TEnv.get_ext_drop ..)

/-- **The first `forGoOn`**, read after `continue := false`: neither `return`
nor `break` is set, whatever `continue` was. -/
theorem forGoOn_body {b : Out C H Γb}
    (hr : TEnv.get ((inner f).ret.ext hp) (b.drop hb).st.env = rv)
    (hk : TEnv.get (brkIx.ext hp) (b.drop hb).st.env = bv) :
    (forGoOn f.ret hp hb).evalT (setFlag ((cntIx.ext hp).ext hb) false b).st =
      .ok (!rv && !bv) :=
  forGoOn_eval ((forReset_get b (inner f).ret nofun).trans hr)
    ((forReset_get b brkIx nofun).trans hk)

/-- **The weakened update leaves every hidden Boolean local** of the loop's
context, its own locals popped. -/
theorem forUpdate_get {σ : State C Γb}
    {w : Out C σ.H (u.wk ((past th).trans (Thin.ofExt (hp.trans hb)))).1}
    (hw : (u.wk ((past th).trans (Thin.ofExt (hp.trans hb)))).2.2.run σ = .ok w)
    (j : Idx (loopCtx Γt) (.val .bool)) (hj : (past th).Drops j) :
    TEnv.get ((j.ext hp).ext hb) (w.st.drop (u.wk _).2.2.ext).env =
      TEnv.get ((j.ext hp).ext hb) σ.env :=
  (TEnv.get_ext_drop ..).symm.trans (((Prog.run_thin u _ σ).2 w hw).get_bool
    (Prog.wk_over u _) (Idx.ext_trans _ _ _ ▸ hj.trans_ofExt _))

/-- **The second `forGoOn`**, read after the update: as before it. -/
theorem forGoOn_update (hf : f.Hidden th) {b : Out C H Γb}
    {w : Out C (setFlag ((cntIx.ext hp).ext hb) false b).st.H
      (u.wk ((past th).trans (Thin.ofExt (hp.trans hb)))).1}
    (hw : (u.wk ((past th).trans (Thin.ofExt (hp.trans hb)))).2.2.run
      (setFlag ((cntIx.ext hp).ext hb) false b).st = .ok w)
    (hr : TEnv.get ((inner f).ret.ext hp) (b.drop hb).st.env = rv)
    (hk : TEnv.get (brkIx.ext hp) (b.drop hb).st.env = bv) :
    (forGoOn f.ret hp hb).evalT (w.st.drop (u.wk _).2.2.ext) = .ok (!rv && !bv) :=
  forGoOn_eval
    ((forUpdate_get hw _ (hf.inner.drops _ (Flags.ret_mem _))).trans
      ((forReset_get b (inner f).ret nofun).trans hr))
    ((forUpdate_get hw _ (brk_drops th)).trans ((forReset_get b brkIx nofun).trans hk))

/-- Where the update runs, `continue` reset: the source's state at the body's
end, all locals popped. -/
theorem forBody_thin (th : Thin Γ Γt) {hp : Ext (loopCtx Γt) Γc} {hb : Ext Γc Γb}
    (b : Out C H Γb) :
    (setFlag ((cntIx.ext hp).ext hb) false b).thin
        ((past th).trans (Thin.ofExt (hp.trans hb))) =
      (b.drop hb).thin ((past th).trans (Thin.ofExt hp)) := by
  have hd : ((past th).trans (Thin.ofExt (hp.trans hb))).Drops ((cntIx.ext hp).ext hb) :=
    Idx.ext_trans _ _ _ ▸ (Thin.Drops.here _).drop.trans_ofExt _
  simp only [Out.thin, setFlag, (set_thin hd false b.st).1, State.thin_trans_ofExt, Out.drop,
    State.drop, TEnv.drop_trans]

/-- **The turn's end**: its state, `go` set to `g` and every local popped, is
the source's at the end `w` of what ran last, over the heap grown since. -/
theorem forEnd_thin (th : Thin Γ Γt) {hp : Ext (loopCtx Γt) Γc} {hb : Ext Γc Γb}
    (g : Bool) (w : Out C H Γb) :
    (((setFlag ((go.ext hp).ext hb) g w).drop hb).drop hp).thin (past th) =
      w.thin ((past th).trans (Thin.ofExt (hp.trans hb))) := by
  have hd : ((past th).trans (Thin.ofExt (hp.trans hb))).Drops ((go.ext hp).ext hb) :=
    Idx.ext_trans _ _ _ ▸ (Thin.Drops.here _).trans_ofExt _
  have hs := (set_thin hd g w.st).1
  simp only [State.thin_trans_ofExt, State.drop, TEnv.drop_trans] at hs
  simp only [Out.thin, setFlag, State.thin_trans_ofExt, Out.drop, State.drop, TEnv.drop_trans]
  simp only [← hs]

/-- **The turn's end**: `go` reads `g`, every other Boolean local of the loop's
context what it held in `w`. -/
theorem forEnd_get {hp : Ext (loopCtx Γt) Γc} {hb : Ext Γc Γb} (g : Bool) (w : Out C H Γb) :
    TEnv.get go (((setFlag ((go.ext hp).ext hb) g w).drop hb).drop hp).st.env = g ∧
      ∀ j : Idx (loopCtx Γt) (.val .bool), j ≠ go →
        TEnv.get j (((setFlag ((go.ext hp).ext hb) g w).drop hb).drop hp).st.env =
          TEnv.get ((j.ext hp).ext hb) w.st.env := by
  have hs := get_set_flag ((go.ext hp).ext hb) g w.st
  have hd : ∀ j : Idx (loopCtx Γt) (.val .bool),
      TEnv.get j (((setFlag ((go.ext hp).ext hb) g w).drop hb).drop hp).st.env =
        TEnv.get ((j.ext hp).ext hb) (setFlag ((go.ext hp).ext hb) g w).st.env := fun _ =>
    ((TEnv.get_ext_drop ..).trans (TEnv.get_ext_drop ..)).symm
  exact ⟨(hd _).trans hs.1, fun j hj => (hd j).trans (hs.2 _ (ext_ne (ext_ne hj _) _))⟩

section Run

variable (ht : (pre.wk (past th)).2.2.run o.st = .ok p)
  (hc : c.evalT (p.thin (pre.wk (past th)).2.1).st = .ok true)
include ht hc

/-- **The body halts**: so does the turn. -/
theorem forStep_body_halt
    (hrun : body'.run (setFlag (go.ext (pre.wk (past th)).2.2.ext) true p).st = .error e) :
    forStep th f pre c u body' o = .error e :=
  forStep_eq (forTurn_body_halt ht (((forPre_run th pre c o.st).2 p ht).1.trans hc) hrun)

variable {b : Out C (setFlag (go.ext (pre.wk (past th)).2.2.ext) true p).st.H Γb}
  (hrun : body'.run (setFlag (go.ext (pre.wk (past th)).2.2.ext) true p).st = .ok b)
  {ob : Out C (p.thin (pre.wk (past th)).2.1).st.H Γ}
  (ho : (b.drop body'.ext).thin (bodyThin th pre) = ob)
include hrun ho

/-- **`break` or `return` is set**: the update is skipped; `go` and `continue`
are cleared, `break`, `return` and every other Boolean local of the loop's
context are as the body left them, and so is the source's state, all locals
popped. -/
theorem forStep_skip {rv bv : Bool}
    (hr : TEnv.get ((inner f).ret.ext (pre.wk (past th)).2.2.ext) (b.drop body'.ext).st.env = rv)
    (hk : TEnv.get (brkIx.ext (pre.wk (past th)).2.2.ext) (b.drop body'.ext).st.env = bv)
    (hj : (rv || bv) = true) :
    ∃ t, forStep th f pre c u body' o = .ok t ∧
      t.thin (past th) =
        (Out.drop pre.ext ((o.thin (past th)).cat (p.thin (pre.wk (past th)).2.1))).cat ob ∧
      LoopFlags f t.st.env bv false rv false ∧
      ∀ j : Idx (loopCtx Γt) (.val .bool), j ≠ go → j ≠ cntIx →
        TEnv.get j t.st.env =
          TEnv.get (j.ext (pre.wk (past th)).2.2.ext) (b.drop body'.ext).st.env := by
  have hg := (forGoOn_body hr hk).trans (congrArg Except.ok
    (show (!rv && !bv) = false by rw [← Bool.not_or, hj]; rfl))
  have hn := get_set_flag ((cntIx.ext (pre.wk (past th)).2.2.ext).ext body'.ext) false b.st
  have he := forEnd_get (hp := (pre.wk (past th)).2.2.ext) (hb := body'.ext) false
    (setFlag ((cntIx.ext (pre.wk (past th)).2.2.ext).ext body'.ext) false b)
  have hj' : ∀ j : Idx (loopCtx Γt) (.val .bool), j ≠ go → j ≠ cntIx → _ = _ := fun j h₁ h₂ =>
    (he.2 j h₁).trans (forReset_get b j h₂)
  refine ⟨_, forStep_eq (forTurn_skip ht
    (((forPre_run th pre c o.st).2 p ht).1.trans hc) hrun hg), ?_, ?_⟩
  · have h := (forEnd_thin th (hp := (pre.wk (past th)).2.2.ext) (hb := body'.ext) false
      (setFlag ((cntIx.ext (pre.wk (past th)).2.2.ext).ext body'.ext) false b)).trans
        ((forBody_thin th b).trans ho)
    exact congrArg (Out.cat (Out.drop pre.ext
      ((o.thin (past th)).cat (p.thin (pre.wk (past th)).2.1)))) h
  · exact ⟨⟨(hj' brkIx nofun nofun).trans hk, (he.2 cntIx nofun).trans hn.1,
      (hj' (inner f).ret nofun nofun).trans hr, he.1⟩, hj'⟩

/-- **The update halts** after a body that set neither flag: so does the
turn. -/
theorem forStep_update_halt
    (hr : TEnv.get ((inner f).ret.ext (pre.wk (past th)).2.2.ext)
      (b.drop body'.ext).st.env = false)
    (hk : TEnv.get (brkIx.ext (pre.wk (past th)).2.2.ext) (b.drop body'.ext).st.env = false)
    (hu : u.run ob.st = .error e) :
    forStep th f pre c u body' o = .error e := by
  have ho' := (forBody_thin th b).trans ho
  subst ho'
  have hu' := (Prog.run_thin u
    ((past th).trans (Thin.ofExt ((pre.wk (past th)).2.2.ext.trans body'.ext)))
    (setFlag ((cntIx.ext (pre.wk (past th)).2.2.ext).ext body'.ext) false b).st).1.trans hu
  exact forStep_eq (forTurn_update_halt ht (((forPre_run th pre c o.st).2 p ht).1.trans hc) hrun
    (forGoOn_body hr hk) ((Out.map_thin_error _).1 hu'))

/-- **Neither flag is set**: the update runs as the source's from the body's
end; the turn ends with `go` set and the other flags clear, the source's state
after the update, all locals popped, and every other hidden Boolean local as
the body left it. -/
theorem forStep_update (hf : f.Hidden th) {w₀ : Out C ob.st.H Γu}
    (hr : TEnv.get ((inner f).ret.ext (pre.wk (past th)).2.2.ext)
      (b.drop body'.ext).st.env = false)
    (hk : TEnv.get (brkIx.ext (pre.wk (past th)).2.2.ext) (b.drop body'.ext).st.env = false)
    (hu : u.run ob.st = .ok w₀) :
    ∃ t, forStep th f pre c u body' o = .ok t ∧
      t.thin (past th) = Out.drop u.ext
        (((Out.drop pre.ext ((o.thin (past th)).cat
          (p.thin (pre.wk (past th)).2.1))).cat ob).cat w₀) ∧
      LoopFlags f t.st.env false false false true ∧
      ∀ j : Idx (loopCtx Γt) (.val .bool), (past th).Drops j → j ≠ go → j ≠ cntIx →
        TEnv.get j t.st.env =
          TEnv.get (j.ext (pre.wk (past th)).2.2.ext) (b.drop body'.ext).st.env := by
  have ho' := (forBody_thin th b).trans ho
  subst ho'
  have hru := Prog.run_thin u
    ((past th).trans (Thin.ofExt ((pre.wk (past th)).2.2.ext.trans body'.ext)))
    (setFlag ((cntIx.ext (pre.wk (past th)).2.2.ext).ext body'.ext) false b).st
  obtain ⟨w, hw, hw₀⟩ := tmap_ok_inv (hru.1.trans hu)
  have hv := Prog.wk_over u
    ((past th).trans (Thin.ofExt ((pre.wk (past th)).2.2.ext.trans body'.ext)))
  have hn := get_set_flag ((cntIx.ext (pre.wk (past th)).2.2.ext).ext body'.ext) false b.st
  have hrd := hf.inner.drops _ (Flags.ret_mem _)
  have he := forEnd_get (hp := (pre.wk (past th)).2.2.ext) (hb := body'.ext) true
    (Out.drop (u.wk _).2.2.ext
      ((setFlag ((cntIx.ext (pre.wk (past th)).2.2.ext).ext body'.ext) false b).cat w))
  have hj : ∀ j : Idx (loopCtx Γt) (.val .bool), (past th).Drops j → j ≠ go → j ≠ cntIx →
      _ = _ := fun j hd h₁ h₂ =>
    (he.2 j h₁).trans ((forUpdate_get hw j hd).trans (forReset_get b j h₂))
  refine ⟨_, forStep_eq (forTurn_update ht (((forPre_run th pre c o.st).2 p ht).1.trans hc) hrun
    (forGoOn_body hr hk) hw (forGoOn_update hf hw hr hk)), ?_,
    ⟨(hj brkIx (brk_drops th) nofun nofun).trans hk,
      (he.2 cntIx nofun).trans ((forUpdate_get hw cntIx (Thin.Drops.here _).drop).trans hn.1),
      (hj (inner f).ret hrd nofun nofun).trans hr, he.1⟩, hj⟩
  have h := (forEnd_thin th (hp := (pre.wk (past th)).2.2.ext) (hb := body'.ext) true
    (Out.drop (u.wk _).2.2.ext
      ((setFlag ((cntIx.ext (pre.wk (past th)).2.2.ext).ext body'.ext) false b).cat w))).trans
        (Out.thin_drop hv _)
  subst hw₀
  exact congrArg (Out.cat (Out.drop pre.ext
    ((o.thin (past th)).cat (p.thin (pre.wk (past th)).2.1)))) h

end Run

end Body

/-! ## Instances: a body that does nothing, and one that breaks -/

section Instances

variable {σ : State C (loopCtx Γt)} {g : Bool} {p₀ : Out C (σ.thin (past th)).H Γc}

/-- An empty body, from clear flags: the update runs after the prefix, and the
loop goes on with every flag clear. -/
example (hf : f.Hidden th) (hσ : LoopFlags f σ.env false false false g)
    (hp : pre.run (σ.thin (past th)) = .ok p₀) (hc : c.evalT p₀.st = .ok true)
    {w₀ : Out C p₀.st.H Γu} (hu : u.run (p₀.st.drop pre.ext) = .ok w₀) :
    ∃ t, forStep th f pre c u .nil ⟨σ, List.prefix_refl _⟩ = .ok t ∧
      t.st.thin (past th) = w₀.st.drop u.ext ∧ LoopFlags f t.st.env false false false true := by
  obtain ⟨p, ht, rfl, hs, -, hk⟩ :=
    forStep_enter (th := th) (o := (⟨σ, List.prefix_refl _⟩ : Out C σ.H _)) hp
  obtain ⟨t, h₁, h₂, h₃, -⟩ := forStep_update (f := f) (body' := .nil) ht hc rfl
    (ob := ⟨p.st.thin _ |>.drop pre.ext, List.prefix_refl _⟩)
    (by have h := congrArg Out.st hs
        simp only [Out.thin, Out.drop] at h ⊢
        simp only [← h]; rfl) hf
    ((hk _ (hf.inner.drops _ (Flags.ret_mem _)) nofun).trans hσ.ret)
    ((hk _ (brk_drops th) nofun).trans hσ.brk) hu
  exact ⟨t, h₁, congrArg Out.st h₂, h₃⟩

/-- `break;` as the body: the loop stops with `break` set, in the state after
the prefix; the update, whatever it is, is skipped. -/
example (hf : f.Hidden th) (hσ : LoopFlags f σ.env false false false g)
    (hp : pre.run (σ.thin (past th)) = .ok p₀) (hc : c.evalT p₀.st = .ok true) :
    ∃ t, forStep th f pre c u (one (set (brkIx.ext (pre.wk (past th)).2.2.ext) true))
        ⟨σ, List.prefix_refl _⟩ = .ok t ∧
      t.st.thin (past th) = p₀.st.drop pre.ext ∧ LoopFlags f t.st.env true false false false := by
  obtain ⟨p, ht, rfl, hs, -, hk⟩ :=
    forStep_enter (th := th) (o := (⟨σ, List.prefix_refl _⟩ : Out C σ.H _)) hp
  have hb := set_thin ((brk_drops th).trans_ofExt (pre.wk (past th)).2.2.ext) true
    (setFlag (go.ext (pre.wk (past th)).2.2.ext) true p).st
  obtain ⟨t, h₁, h₂, h₃, -⟩ := forStep_skip (f := f) (u := u) ht hc
    ((one_run _ _).trans (set_run (brkIx.ext (pre.wk (past th)).2.2.ext) true _)) rfl
    ((hb.2.2 _ (ext_ne (nofun : (inner f).ret ≠ brkIx) _)).trans
      ((hk _ (hf.inner.drops _ (Flags.ret_mem _)) nofun).trans hσ.ret)) hb.2.1 rfl
  exact ⟨t, h₁, (congrArg Out.st h₂).trans (hb.1.trans (congrArg Out.st hs)), h₃⟩

end Instances

end Turn

end XLower

end Solidity

/-! ## Axioms -/

/-- info: 'Solidity.XLower.LoopFlags.cond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.LoopFlags.cond
/-- info: 'Solidity.XLower.forStart_thin' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.forStart_thin
/-- info: 'Solidity.XLower.forPre_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forPre_run
/-- info: 'Solidity.XLower.forPre_go' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.XLower.forPre_go
/-- info: 'Solidity.XLower.forStep_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forStep_enter
/-- info: 'Solidity.XLower.forStep_pre_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forStep_pre_halt
/-- info: 'Solidity.XLower.forStep_cond_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forStep_cond_halt
/-- info: 'Solidity.XLower.forStep_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forStep_done
/-- info: 'Solidity.XLower.forGoOn_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forGoOn_body
/-- info: 'Solidity.XLower.forGoOn_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forGoOn_update
/-- info: 'Solidity.XLower.forStep_body_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forStep_body_halt
/-- info: 'Solidity.XLower.forStep_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forStep_skip
/-- info: 'Solidity.XLower.forStep_update_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forStep_update_halt
/-- info: 'Solidity.XLower.forStep_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forStep_update
