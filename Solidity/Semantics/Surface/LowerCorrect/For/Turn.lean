import Solidity.Semantics.Surface.LowerCorrect.ForSource
import Solidity.Semantics.Surface.LowerCorrect.ForTurn
import Solidity.Semantics.Surface.LowerCorrect.Relation
import Solidity.Semantics.Surface.LowerCorrect.TurnMatch

/-!
# One source turn of `for` against one target turn

`ForRel` relates the source loop's state and stop flag to the lowered loop's
state; `forTurn_rel` keeps it over one turn, the body's simulation (`ProgOk`)
a hypothesis.  The cases:

* the prefix or the condition halts, or the condition is false: in
  `forTurn_rel` itself;
* the body halts: `forBody_sim`, in `forTurn_rel`;
* the body ends normally or by `continue`: `forRel_update`, the update run, its
  halt included;
* the body ends by `break` or `return`: `forRel_skip`, the update skipped.
-/

namespace Solidity

variable {C : Contract}

namespace XLower

variable {Γ Γt Γc Γ₁ Γu Γb : Ctx} {th : Thin Γ Γt} {f : Flags Γt}

/-! ## The flags of the body -/

private theorem has_iff {i : Idx Γt (.val .bool)} : f.Has i ↔ i ∈ f.all := by
  obtain ⟨r, _ | ⟨b, k⟩⟩ := f <;> simp [Flags.Has, Flags.all]

/-- The interface's flag condition gives that of `Flags/Hidden.lean`. -/
private theorem Flags.Ok.toHidden (h : f.Ok th) : f.Hidden th := by
  refine ⟨fun i hi => h.hidden i (has_iff.2 hi), ?_⟩
  obtain ⟨r, _ | ⟨b, k⟩⟩ := f
  · simp [Flags.all]
  · simpa [Flags.all, not_or] using
      ⟨⟨(h.brk_ne_ret _ rfl).symm, (h.cont_ne_ret _ rfl).symm⟩, h.brk_ne_cont _ rfl⟩

/-- **The body's flags** are hidden and distinct where it runs. -/
theorem Flags.Ok.forBody (h : f.Ok th) (pre : Prog C Γ Γc) :
    ((inner f).ext (pre.wk (past th)).2.2.ext).Ok (bodyThin th pre) :=
  have hh := h.toHidden.inner.ofExt (pre.wk (past th)).2.2.ext
  ⟨fun i hi => hh.drops i (has_iff.1 hi), fun _ hp => (hh.loop_ne hp).1,
    fun _ hp => (hh.loop_ne hp).2.1, fun _ hp => (hh.loop_ne hp).2.2⟩

/-! ## The relation at the loop head -/

/-- **The loop's state relation**, from the state `σt` before the loop: the
source's state is the target's thinned; `go` is set exactly at `.go` and
`return` exactly at `.ret`, `continue` is clear, and so is `break` while the
loop goes on; every hidden Boolean local of the enclosing scope but its
`return` is as in `σt`. -/
structure ForRel (th : Thin Γ Γt) (f : Flags Γt) (σt : State C Γt)
    (x : Out C σt.H Γ × Stop) (t : Out C σt.H (loopCtx Γt)) : Prop where
  state : t.thin (past th) = x.1
  flags : ∃ b, LoopFlags f t.st.env b false (x.2 == .ret) (x.2 == .go) ∧ (x.2 = .go → b = false)
  keep : ∀ j : Idx Γt (.val .bool), th.Drops j → j ≠ f.ret →
    TEnv.get j.there.there.there t.st.env = TEnv.get j σt.env

section Turn

variable {σt : State C Γt} {pre : Prog C Γ Γc} {c : Val C Γc .bool} {u : Prog C Γ Γu}
  {body' : Prog C (pre.wk (past th)).1 Γb} {o : Out C σt.H (loopCtx Γt)}
  {p : Out C o.st.H (pre.wk (past th)).1}

/-- Where the body starts: `go` set after the prefix. -/
abbrev forBodyStart (p : Out C o.st.H (pre.wk (past th)).1) : Out C o.st.H (pre.wk (past th)).1 :=
  setFlag (go.ext (pre.wk (past th)).2.2.ext) true p

/-- What the body's lowering leaves at the completion `j`: the `return` and
`break` flags name it, and the enclosing scope's hidden Boolean locals but its
`return` are as before the turn. -/
theorem Left.forBody {j : Option Jump} {τ : State C (pre.wk (past th)).1}
    (h : Left (bodyThin th pre) ((inner f).ext (pre.wk (past th)).2.2.ext) (forBodyStart p).st j τ)
    (hk : ∀ i : Idx (loopCtx Γt) (.val .bool), (past th).Drops i → i ≠ go →
      TEnv.get (i.ext (pre.wk (past th)).2.2.ext) (forBodyStart p).st.env = TEnv.get i o.st.env) :
    TEnv.get ((inner f).ret.ext (pre.wk (past th)).2.2.ext) τ.env = (j == some .ret) ∧
      TEnv.get (brkIx.ext (pre.wk (past th)).2.2.ext) τ.env = (j == some .brk) ∧
      ∀ i : Idx Γt (.val .bool), th.Drops i → i ≠ f.ret →
        TEnv.get (i.there.there.there.ext (pre.wk (past th)).2.2.ext) τ.env =
          TEnv.get i.there.there.there o.st.env := by
  refine ⟨h.flags.ret, (h.flags.loop _ rfl).1, fun i hi hne => ?_⟩
  have hd : (past th).Drops i.there.there.there := hi.drop.drop.drop
  exact (h.keep _ (hd.trans_ofExt _) fun hh =>
    Flags.not_mem_ext (not_mem_inner hne) _ (has_iff.1 hh)).trans (hk _ hd nofun)

/-- **The body's hypothesis at a turn**: its two runs are in `Sim`, the source's
from where the source's prefix ends, its locals popped. -/
theorem forBody_sim {body : XProg C Γ Γ₁} (hB : ProgOk body) (hf : f.Ok th)
    (hl : body.lower (bodyThin th pre) ((inner f).ext (pre.wk (past th)).2.2.ext) =
      .ok ⟨Γb, body'⟩)
    (hσ : (inner f).ext (pre.wk (past th)).2.2.ext |>.At none (forBodyStart p).st)
    (hs : (forBodyStart p).thin (bodyThin th pre) =
      Out.drop pre.ext (p.thin (pre.wk (past th)).2.1)) :
    Sim (bodyThin th pre) ((inner f).ext (pre.wk (past th)).2.2.ext) (bodyThin th pre) .refl
      (forBodyStart p).st
      (XRun.scope body.ext (body.run (Out.drop pre.ext (p.thin (pre.wk (past th)).2.1)).st))
      ((body'.run (forBodyStart p).st).map (Out.drop body'.ext)) := by
  have h := hB _ _ body' (hf.forBody pre) hl _ hσ
  have he : TEnv.thin (bodyThin th pre) (forBodyStart p).st.env =
      (Out.drop pre.ext (p.thin (pre.wk (past th)).2.1)).st.env := by
    injection congrArg Out.st hs with _ _ _ he
  exact (congrArg (fun e : TEnv C p.st.H Γ => Sim (bodyThin th pre)
    ((inner f).ext (pre.wk (past th)).2.2.ext) (bodyThin th pre) .refl (forBodyStart p).st
      (XRun.scope body.ext (body.run (p.st.withEnv e)))
      ((body'.run (forBodyStart p).st).map (Out.drop body'.ext))) he).mp h

variable (ht : (pre.wk (past th)).2.2.run o.st = .ok p)
  (hc : c.evalT (p.thin (pre.wk (past th)).2.1).st = .ok true)
  {b : Out C (forBodyStart p).st.H Γb} (hrun : body'.run (forBodyStart p).st = .ok b)
  {ob : Out C (p.thin (pre.wk (past th)).2.1).st.H Γ}
  (ho : (b.drop body'.ext).thin (bodyThin th pre) = ob)
  (hkeep : ∀ j : Idx Γt (.val .bool), th.Drops j → j ≠ f.ret →
    TEnv.get j.there.there.there o.st.env = TEnv.get j σt.env)
  (hk : ∀ i : Idx (loopCtx Γt) (.val .bool), (past th).Drops i → i ≠ go →
    TEnv.get (i.ext (pre.wk (past th)).2.2.ext) (forBodyStart p).st.env = TEnv.get i o.st.env)
include ht hc hrun ho hkeep hk

/-- **The body went on** (normally or by `continue`): the update runs on both
sides, and the loop goes on where it ends or halts as it halts. -/
theorem forRel_update (hf : f.Ok th) {j : Option Jump}
    (hL : Left (bodyThin th pre) ((inner f).ext (pre.wk (past th)).2.2.ext) (forBodyStart p).st j
      (b.st.drop body'.ext))
    (hj : j = none ∨ j = some .cont) {r : TRes (Out C σt.H Γ × Stop)}
    (he : ∀ e, u.run ob.st = .error e → r = .error e)
    (hw : ∀ w, u.run ob.st = .ok w → r = .ok (Out.drop u.ext
      (((Out.drop pre.ext ((o.thin (past th)).cat
        (p.thin (pre.wk (past th)).2.1))).cat ob).cat w), .go)) :
    TRes.Rel (ForRel th f σt) r (forStep th f pre c u body' o) := by
  obtain ⟨hr, hb, hi⟩ := hL.forBody hk
  have hr' : (j == some .ret) = false := by rcases hj with rfl | rfl <;> rfl
  have hb' : (j == some .brk) = false := by rcases hj with rfl | rfl <;> rfl
  rw [hr'] at hr
  rw [hb'] at hb
  cases hu : u.run ob.st with
  | error e =>
    rw [he e hu, forStep_update_halt ht hc hrun ho hr hb hu]
    rfl
  | ok w =>
    obtain ⟨t, h₁, h₂, h₃, h₄⟩ := forStep_update ht hc hrun ho hf.toHidden hr hb hu
    rw [hw w hu, h₁]
    exact ⟨h₂, ⟨false, h₃, fun _ => rfl⟩, fun i hd hne =>
      ((h₄ _ hd.drop.drop.drop nofun nofun).trans (hi i hd hne)).trans (hkeep i hd hne)⟩

/-- **The body stopped the loop** (by `break` or `return`): the update is
skipped on both sides and the loop ends in the body's state. -/
theorem forRel_skip {j : Jump} {k : Stop}
    (hL : Left (bodyThin th pre) ((inner f).ext (pre.wk (past th)).2.2.ext) (forBodyStart p).st
      (some j) (b.st.drop body'.ext))
    (hj : j = .brk ∧ k = .done ∨ j = .ret ∧ k = .ret) :
    TRes.Rel (ForRel th f σt)
      (.ok ((Out.drop pre.ext ((o.thin (past th)).cat
        (p.thin (pre.wk (past th)).2.1))).cat ob, k))
      (forStep th f pre c u body' o) := by
  obtain ⟨hr, hb, hi⟩ := hL.forBody hk
  obtain ⟨t, h₁, h₂, h₃, h₄⟩ := forStep_skip (u := u) ht hc hrun ho hr hb
    (by rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)
  rw [h₁]
  refine ⟨h₂, ⟨some j == some .brk, ?_, ?_⟩, fun i hd hne =>
    ((h₄ i.there.there.there nofun nofun).trans (hi i hd hne)).trans (hkeep i hd hne)⟩
  · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h₃
  · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact nofun

end Turn

/-! ## One turn -/

/-- **One turn of each loop**, from related states where the loop goes on: both
halt alike, or both end in related states. -/
theorem forTurn_rel {pre : Prog C Γ Γc} {c : Val C Γc .bool} {body : XProg C Γ Γ₁}
    {u : Prog C Γ Γu} (hB : ProgOk body) (hf : f.Ok th)
    {body' : Prog C (pre.wk (past th)).1 Γb}
    (hl : body.lower (bodyThin th pre) ((inner f).ext (pre.wk (past th)).2.2.ext) =
      .ok ⟨Γb, body'⟩)
    {σt : State C Γt} {x : Out C σt.H Γ × Stop} {o : Out C σt.H (loopCtx Γt)}
    (hR : ForRel th f σt x o) (hgo : x.2 = .go) :
    TRes.Rel (ForRel th f σt)
      (XRun.forTurn pre.ext pre.runR c body.ext body.run u.ext u.runR x)
      (forStep th f pre c u body' o) := by
  obtain ⟨x, k⟩ := x
  obtain ⟨rfl, ⟨bv, hfl, hbv⟩, hkeep⟩ := hR
  cases hgo
  cases hbv rfl
  cases hp : pre.run (o.thin (past th)).st with
  | error e => rw [XRun.forTurn_pre_halt hp, forStep_pre_halt hp]; rfl
  | ok p₀ =>
  cases hv : c.evalT p₀.st with
  | error e => rw [XRun.forTurn_cond_halt hp hv, forStep_cond_halt hp hv]; rfl
  | ok v =>
  cases v with
  | false =>
    obtain ⟨t, h₁, h₂, h₃, h₄⟩ :=
      forStep_done (u := u) (body' := body') hf.toHidden hfl hp hv
    rw [XRun.forTurn_cond_false hp hv rfl, h₁]
    exact ⟨h₂, ⟨false, h₃, nofun⟩, fun i hd hne =>
      (h₄ _ hd.drop.drop.drop nofun).trans (hkeep i hd hne)⟩
  | true =>
  obtain ⟨p, ht, rfl, hs, -, hk⟩ := forStep_enter hp
  have hσ : ((inner f).ext (pre.wk (past th)).2.2.ext).At none (forBodyStart p).st := by
    refine ⟨(hk _ (hf.toHidden.inner.drops _ (Flags.ret_mem _)) nofun).trans hfl.ret, ?_, nofun⟩
    rintro _ ⟨⟩
    exact ⟨(hk _ (brk_drops th) nofun).trans hfl.brk,
      (hk cntIx (Thin.Drops.here _).drop nofun).trans hfl.cnt⟩
  have hS := forBody_sim hB hf hl hσ hs
  rcases hx : body.run (Out.drop pre.ext (p.thin (pre.wk (past th)).2.1)).st
    with e | (ob | ⟨j, ob⟩) <;> rw [hx] at hS <;>
    cases hrun : body'.run (forBodyStart p).st <;> rw [hrun] at hS
  case error.error =>
    cases hS
    rw [XRun.forTurn_body_halt hp hv rfl hx, forStep_body_halt ht hv hrun]
    rfl
  case ok.normal.ok b =>
    obtain ⟨ho, hL⟩ := hS
    exact forRel_update ht hv hrun ho.symm hkeep hk hf hL (.inl rfl)
      (fun e he => XRun.forTurn_normal_upd_halt hp hv rfl hx he)
      (fun w hw => XRun.forTurn_normal hp hv rfl hx hw)
  case ok.jump.ok b =>
    obtain ⟨ho, hL⟩ := hS
    cases j with
    | cont =>
      exact forRel_update ht hv hrun ho.symm hkeep hk hf hL (.inr rfl)
        (fun e he => XRun.forTurn_cont_upd_halt hp hv rfl hx he)
        (fun w hw => XRun.forTurn_cont hp hv rfl hx hw)
    | brk =>
      rw [XRun.forTurn_brk hp hv rfl hx]
      exact forRel_skip ht hv hrun ho.symm hkeep hk hL (.inl ⟨rfl, rfl⟩)
    | ret =>
      rw [XRun.forTurn_ret hp hv rfl hx]
      exact forRel_skip ht hv hrun ho.symm hkeep hk hL (.inr ⟨rfl, rfl⟩)
  all_goals exact hS.elim

end XLower

end Solidity

/-! ## Axioms -/

/-- info: 'Solidity.XLower.forTurn_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forTurn_rel
