import Solidity.Semantics.Surface.LowerCorrect.For.Turn

/-!
# The `for` and `while` case of the loop lowering

`XLower.forCase` proves `XLower.ForCase` (`LowerCorrect/Relation.lean`): a
lowered `XStmt.loop` simulates its source, the body's simulation a hypothesis.
The two loops are matched turn by turn (`forTurn_rel`, `For/Turn.lean`)
through `TLoop.run_rel`, so they halt alike, divergence included, or end in
related states (`forLoop_rel`); `ForRel.leave` reads those as `Sim` once the
source has left its loop and the target has popped its flags.
-/

namespace Solidity

variable {C : Contract}

namespace XLower

variable {Γ Γt Γc Γ₁ Γu Γb : Ctx} {th : Thin Γ Γt} {f : Flags Γt}

/-- **The two loops run alike** from the state before the loop: the same halt,
or related states where the source loop has stopped. -/
theorem forLoop_rel {pre : Prog C Γ Γc} {c : Val C Γc .bool} {body : XProg C Γ Γ₁}
    {u : Prog C Γ Γu} (hB : ProgOk body) (hf : f.Ok th)
    {body' : Prog C (pre.wk (past th)).1 Γb}
    (hl : body.lower (bodyThin th pre) ((inner f).ext (pre.wk (past th)).2.2.ext) =
      .ok ⟨Γb, body'⟩)
    {σt : State C Γt} (hσ : f.At none σt) :
    TRes.Rel (fun x t => ForRel th f σt x t ∧ x.2 ≠ .go)
      (TLoop.run (XRun.forTurn pre.ext pre.runR c body.ext body.run u.ext u.runR) XRun.forGoes
        ((⟨σt.thin th, List.prefix_refl _⟩ : Out C σt.H Γ), .go))
      (TLoop.run (forStep th f pre c u body') (fun o => (flag go).evalT o.st)
        (⟨forStart σt, List.prefix_refl _⟩ : Out C σt.H (loopCtx Γt))) := by
  have hgo : ∀ {x : Out C σt.H Γ × Stop} {v : Bool}, XRun.forGoes x = .ok v → (x.2 == .go) = v :=
    fun h => Except.ok.inj h
  refine TLoop.run_rel (R := ForRel th f σt) (fun x t h => ?_)
    (fun x t h hx => forTurn_rel hB hf hl h (eq_of_beq (hgo hx)))
    (fun x t h hx => ⟨h, ne_of_beq_false (hgo hx)⟩) ?_
  · obtain ⟨_, hfl, -⟩ := h.flags
    exact hfl.cond.symm
  · have hs := forStart_thin th f σt
    refine ⟨?_, ⟨false, ?_, fun _ => rfl⟩, fun i _ _ => hs.2.2 i⟩
    · simp only [Out.thin, hs.1]
    · have h := hs.2.1
      rw [hσ.ret] at h
      exact h

/-- **Leaving the loop**: related states where the source loop has stopped are
in `Sim`, `return` passed on and every other stop a normal end. -/
theorem ForRel.leave {σt : State C Γt} (hf : f.Ok th) (hσ : f.At none σt)
    {x : Out C σt.H Γ × Stop} {t : Out C σt.H (loopCtx Γt)} (h : ForRel th f σt x t)
    (hx : x.2 ≠ .go) :
    Sim th f th .refl σt (XRun.leave (.ok x)) (.ok (Out.drop flagsExt t)) := by
  obtain ⟨x, k⟩ := x
  obtain ⟨rfl, ⟨b, hfl, -⟩, hkeep⟩ := h
  have hout : ∀ p, f.loop = some p → TEnv.get p.1 (t.st.drop flagsExt).env = false ∧
      TEnv.get p.2 (t.st.drop flagsExt).env = false := fun p hp =>
    ⟨(hkeep p.1 (hf.hidden _ (.inr ⟨p, hp, .inl rfl⟩)) (hf.brk_ne_ret p hp)).trans
        (hσ.loop p hp).1,
      (hkeep p.2 (hf.hidden _ (.inr ⟨p, hp, .inr rfl⟩)) (hf.cont_ne_ret p hp)).trans
        (hσ.loop p hp).2⟩
  have hk : ∀ i, XLower.Hidden th i → ¬ f.Has i →
      (TEnv.get i (t.st.drop flagsExt).env : PrimTy.bool.Denote) = TEnv.get i σt.env :=
    fun i hi hn => hkeep i hi fun e => hn (.inl e)
  cases k with
  | go => exact absurd rfl hx
  | done => exact ⟨rfl, ⟨hfl.ret, hout, fun _ => ⟨nofun, nofun⟩⟩, hk⟩
  | ret => exact ⟨rfl, ⟨hfl.ret, hout, fun _ => ⟨nofun, nofun⟩⟩, hk⟩

/-- So the loops' outcomes are in `Sim` once left, a halt included. -/
theorem forRel_sim {σt : State C Γt} (hf : f.Ok th) (hσ : f.At none σt)
    {r : TRes (Out C σt.H Γ × Stop)} {rt : TRes (Out C σt.H (loopCtx Γt))}
    (h : TRes.Rel (fun x t => ForRel th f σt x t ∧ x.2 ≠ .go) r rt) :
    Sim th f th .refl σt (XRun.leave r) (rt.map (Out.drop flagsExt)) := by
  cases r with
  | error => cases rt with
    | error => exact h
    | ok => exact h.elim
  | ok => cases rt with
    | error => exact h.elim
    | ok => exact h.1.leave hf hσ h.2

/-- **The `for` and `while` case**: a lowered loop simulates its source, given
that its body's lowerings do. -/
theorem forCase : ForCase C := by
  intro Γ Γc Γ₁ Γu a pre c body u hB Γt Γt' th f th' s' may hf hl
  obtain ⟨Γb, body', hb, hr⟩ := (XStmt.lower_loop_iff th f a pre c body u _).1 hl
  cases hr
  refine ⟨.refl _, nofun, fun σt hσ => ?_⟩
  have hs : (XStmt.loop a pre c body u).run (σt.thin th) = XRun.leave (TLoop.run
      (XRun.forTurn pre.ext pre.runR c body.ext body.run u.ext u.runR) XRun.forGoes
        ((⟨σt.thin th, List.prefix_refl _⟩ : Out C σt.H Γ), .go)) := by
    rw [XStmt.run]
    exact XRun.loop_eq_leave_run _
  rw [hs, one_run, forBlock_run]
  exact forRel_sim hf hσ (forLoop_rel hB hf hb hσ)

end XLower

end Solidity

/-! ## Axioms -/

/-- info: 'Solidity.XLower.forLoop_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forLoop_rel
/-- info: 'Solidity.XLower.forCase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.forCase
