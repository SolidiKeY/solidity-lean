import Solidity.Semantics.Surface.LowerCorrect.Flags.Hidden
import Solidity.Semantics.Surface.LowerCorrect.Relation
import Solidity.Semantics.Surface.LowerCorrect.SequenceShape

/-!
# The sequences of the surface loop lowering

The cases `nil` and `cons` of the proof of `LowerLoopsCorrect`, as
`LowerCorrect/Relation.lean` asks for them (`SeqCases`): `ProgOk.nil`, and
`ProgOk.cons` from hypotheses on the head and on the rest.  The statements
themselves and the induction are not here.

* The head's locals, which the rest uses: flags stay distinct and hidden, and
  clear, past them (`Flags.Ok.over`, `Flags.At.ext`); what the rest leaves is
  read after they are popped (`Left.after`, `Sim.after`).
* The head halts: `cons_sim_halt`, whatever follows it.
* The head jumps: `cons_sim_jump`; a flag is set (`Flags.At.up`), so the
  target skips the guarded rest as the source skips the rest.
* The head ends normally: `cons_sim_normal`; the rest may end, jump or halt.
  No flag is set, so a guarded rest runs as the rest (`guard_popped`).
-/

namespace Solidity

variable {C : Contract}

/-- What follows a normal end `o` over `Γ₁`, its own locals popped, seen from
`Γ`: over both heap growths, the locals `h` of the head popped too. -/
def XRun.after {H : HTy} {Γ Γ₁ : Ctx} (h : Ext Γ Γ₁) (o : Out C H Γ₁)
    (r : TRes (XOut C o.st.H Γ₁ Γ₁)) : TRes (XOut C H Γ Γ) :=
  r.map fun
    | .normal q => .normal (Out.drop h (o.cat q))
    | .jump j q => .jump j (Out.drop h (o.cat q))

/-- After a normal head, a sequence with its locals popped is its rest with its
locals popped, then the head's. -/
theorem XProg.scope_run_cons_normal {Γ Γ₁ Γ₂ : Ctx} {s : XStmt C Γ Γ₁} {σ : State C Γ}
    {o : Out C σ.H Γ₁} (h : s.run σ = .ok (.normal o)) (P : XProg C Γ₁ Γ₂) :
    XRun.scope (XProg.cons s P).ext ((XProg.cons s P).run σ) =
      XRun.after s.ext o (XRun.scope P.ext (P.run o.st)) := by
  rcases hP : P.run o.st with e | (q | ⟨j, q⟩)
  · rw [XProg.run_cons_normal_halt h hP]; rfl
  · rw [XProg.run_cons_normal_ok h hP]
    show Except.ok (XOut.normal (Out.drop (s.ext.trans P.ext) (o.cat q))) = _
    simp only [Out.drop, State.drop, TEnv.drop_trans]
    rfl
  · rw [XProg.run_cons_normal_jump h hP]; rfl

namespace XLower

variable {Γ Γ₁ Γ₂ Γt Γ₁' Γt' : Ctx} {th : Thin Γ Γt} {f : Flags Γt} {th₁ : Thin Γ₁ Γ₁'}
  {e : Ext Γ Γ₁} {e' : Ext Γt Γ₁'}

/-! ## Flags past the head's locals -/

/-- A flag past pushed locals is a flag read past them. -/
theorem Flags.Has.of_ext {i : Idx Γ₁' (.val .bool)} (h : (f.ext e').Has i) :
    ∃ j, f.Has j ∧ i = j.ext e' := by
  rcases h with rfl | ⟨p, hp, h⟩
  · exact ⟨_, .inl rfl, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    rcases h with rfl | rfl
    · exact ⟨_, .inr ⟨q, hq, .inl rfl⟩, rfl⟩
    · exact ⟨_, .inr ⟨q, hq, .inr rfl⟩, rfl⟩

/-- **Past the head's locals** the flags are still hidden and distinct. -/
theorem Flags.Ok.over (hf : f.Ok th) (ho : Thin.Over e th e' th₁) : (f.ext e').Ok th₁ where
  hidden i hi := by
    obtain ⟨j, hj, rfl⟩ := hi.of_ext
    exact Thin.Drops.over ho (hf.hidden j hj)
  brk_ne_ret p hp := by
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ext_ne (hf.brk_ne_ret q hq) e'
  cont_ne_ret p hp := by
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ext_ne (hf.cont_ne_ret q hq) e'
  brk_ne_cont p hp := by
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ext_ne (hf.brk_ne_cont q hq) e'

/-- Past pushed locals the flags name what they name once those are popped. -/
theorem Flags.at_ext {c : Option Jump} {σ : State C Γ₁'} :
    (f.ext e').At c σ ↔ f.At c (σ.drop e') := by
  constructor
  · intro h
    refine ⟨(TEnv.get_ext_drop f.ret e' σ.env).symm.trans h.ret, fun p hp => ?_, fun hn =>
      h.top (by simp only [Flags.ext, hn, Option.map])⟩
    have := h.loop (p.1.ext e', p.2.ext e') (by simp only [Flags.ext, hp, Option.map])
    exact ⟨(TEnv.get_ext_drop p.1 e' σ.env).symm.trans this.1,
      (TEnv.get_ext_drop p.2 e' σ.env).symm.trans this.2⟩
  · intro h
    refine ⟨(TEnv.get_ext_drop f.ret e' σ.env).trans h.ret, fun p hp => ?_, fun hn =>
      h.top (Option.map_eq_none_iff.1 hn)⟩
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨(TEnv.get_ext_drop q.1 e' σ.env).trans (h.loop q hq).1,
      (TEnv.get_ext_drop q.2 e' σ.env).trans (h.loop q hq).2⟩

/-- **A flag is set exactly after a jump**: what a guard tests. -/
theorem Flags.At.up {c : Option Jump} {σ : State C Γt} (h : f.At c σ) :
    f.up σ.env = c.isSome := by
  obtain ⟨r, _ | ⟨b, k⟩⟩ := f
  · have hr := h.ret
    have ht := h.top rfl
    rcases c with _ | _ | _ | _ <;> simp_all [Flags.up, Flags.all, boolT]
  · have hr := h.ret
    have hl := h.loop _ rfl
    rcases c with _ | _ | _ | _ <;> simp_all [Flags.up, Flags.all, boolT]

/-! ## The rest, seen from before the head -/

/-- Where the rest leaves the target's own Booleans, the sequence leaves them,
once the head's locals are popped. -/
theorem Left.after (ho : Thin.Over e th e' th₁) {σt : State C Γt} {b : Out C σt.H Γ₁'}
    (hb : Left th f σt none (b.st.drop e')) {c : Option Jump} {τ : State C Γ₁'}
    (h : Left th₁ (f.ext e') b.st c τ) : Left th f σt c (τ.drop e') where
  flags := Flags.at_ext.1 h.flags
  keep i hi hn := by
    have hk := h.keep (i.ext e') (Thin.Drops.over ho hi) fun hh =>
      have ⟨_, hj, he⟩ := hh.of_ext
      ext_ne (fun hij : i = _ => hn (hij.symm ▸ hj)) e' he
    rw [TEnv.get_ext_drop, TEnv.get_ext_drop] at hk
    exact hk.trans (hb.keep i hi hn)

/-- **The rest's simulation is the sequence's**, over both heap growths and
with the head's locals popped on both sides. -/
theorem Sim.after (ho : Thin.Over e th e' th₁) {σt : State C Γt} {b : Out C σt.H Γ₁'}
    (hb : Left th f σt none (b.st.drop e')) {r : TRes (XOut C b.st.H Γ₁ Γ₁)}
    {rt : TRes (Out C b.st.H Γ₁')} (h : Sim th₁ (f.ext e') th₁ .refl b.st r rt) :
    Sim th f th .refl σt (XRun.after e (⟨b.st.thin th₁, b.ext⟩ : Out C σt.H Γ₁) r)
      (rt.map fun q => Out.drop e' (b.cat q)) := by
  rcases r with x | (a | ⟨j, a⟩) <;> rcases rt with y | q
  · exact h
  all_goals first | exact h.elim | skip
  all_goals
    obtain ⟨rfl, hq⟩ := h
    refine ⟨?_, Left.after ho hb hq⟩
    exact (Out.thin_drop ho (b.cat q)).symm

/-! ## The sequence, by how the head ends -/

/-- **No flag set**: the guarded rest is the rest, its locals popped. -/
theorem guard_popped {σ : State C Γt} (h : f.At none σ) (Q : Prog C Γt Γt') :
    ((guard f Q).run σ).map (Out.drop (guard f Q).ext) = (Q.run σ).map (Out.drop Q.ext) := by
  rw [guard_run, h.up, guard_ext]
  cases Q.run σ <;> rfl

section Cons

variable {s : XStmt C Γ Γ₁} {P : XProg C Γ₁ Γ₂} {s' : Prog C Γt Γ₁'} {σt : State C Γt}

/-- **The head halts**: so does the sequence on both sides, with that halt,
whatever the rest and guarded or not. -/
theorem cons_sim_halt (h : Sim th f th₁ s'.ext σt (s.run (σt.thin th)) (s'.run σt)) {x : THalt}
    (hx : s'.run σt = .error x) (Q : Prog C Γ₁' Γt') :
    Sim th f th .refl σt (XRun.scope (XProg.cons s P).ext ((XProg.cons s P).run (σt.thin th)))
      (((s'.join Q).run σt).map (Out.drop (s'.join Q).ext)) := by
  rw [XProg.run_cons_halt ((h.error_iff x).2 hx), Prog.join_run_error Q hx]
  exact .error x

/-- **The head jumps**: the source skips the rest, and the target, whose flag
for the jump is set, skips the guarded rest. -/
theorem cons_sim_jump {j : Jump} {b : Out C σt.H Γ₁'}
    (hs : s.run (σt.thin th) = .ok (.jump j ⟨(b.st.drop s'.ext).thin th, b.ext⟩))
    (hx : s'.run σt = .ok b) (hb : Left th f σt (some j) (b.st.drop s'.ext))
    (Q : Prog C Γ₁' Γt') :
    Sim th f th .refl σt (XRun.scope (XProg.cons s P).ext ((XProg.cons s P).run (σt.thin th)))
      (((s'.join (guard (f.ext s'.ext) Q)).run σt).map
        (Out.drop (s'.join (guard (f.ext s'.ext) Q)).ext)) := by
  rw [XProg.run_cons_jump hs, join_guard_run _ Q hx, (Flags.at_ext.2 hb.flags).up, join_guard_ext]
  exact ⟨rfl, hb⟩

/-- **The head ends normally**: what follows it on the target, the rest or its
guard, need only simulate the rest from there. -/
theorem cons_sim_normal (ho : Thin.Over s.ext th s'.ext th₁) {b : Out C σt.H Γ₁'}
    (hs : s.run (σt.thin th) = .ok (.normal ⟨b.st.thin th₁, b.ext⟩))
    (hx : s'.run σt = .ok b) (hb : Left th f σt none (b.st.drop s'.ext)) {Q : Prog C Γ₁' Γt'}
    (hQ : Sim th₁ (f.ext s'.ext) th₁ .refl b.st (XRun.scope P.ext (P.run (b.st.thin th₁)))
      ((Q.run b.st).map (Out.drop Q.ext))) :
    Sim th f th .refl σt (XRun.scope (XProg.cons s P).ext ((XProg.cons s P).run (σt.thin th)))
      (((s'.join Q).run σt).map (Out.drop (s'.join Q).ext)) := by
  rw [XProg.scope_run_cons_normal hs, Prog.join_run_ok Q hx, DeferredSource.join_ext]
  have h := Sim.after ho hb hQ
  cases hr : Q.run b.st with
  | error => rw [hr] at h; exact h
  | ok q =>
    rw [hr] at h
    simp only [Except.map, Out.drop, State.drop, TEnv.drop_trans] at h ⊢
    exact h

end Cons

/-! ## The cases -/

/-- **The empty sequence.** -/
theorem ProgOk.nil : ProgOk (.nil : XProg C Γ Γ) := by
  intro Γt Γt' th f P' _ hl σt hσ
  cases hl
  exact ⟨rfl, hσ, fun _ _ _ => rfl⟩

/-- **A statement, then the rest**, guarded where the statement may set a
flag, given that each lowers correctly. -/
theorem ProgOk.cons {s : XStmt C Γ Γ₁} {P : XProg C Γ₁ Γ₂} (hs : StmtOk s) (hP : ProgOk P) :
    ProgOk (.cons s P) := by
  intro Γt Γt' th f P' hf hl σt hσ
  obtain ⟨Γ₁', th₁, s', may, Γ₂', Q, hls, hlP, hr⟩ := XProg.lower_cons_ok_iff.1 hl
  have ok := hs th f th₁ s' may hf hls
  have hsim := ok.sim σt hσ
  cases hx : s'.run σt with
  | error x => cases may <;> cases hr <;> exact cons_sim_halt hsim hx _
  | ok b =>
    rw [hx] at hsim
    rcases hsim.of_ok with ⟨hn, hb⟩ | ⟨j, hj, hb⟩
    · have hc := Flags.at_ext.2 hb.flags
      have hQ := hP th₁ (f.ext s'.ext) Q (hf.over ok.over) hlP b.st hc
      cases may <;> cases hr
      · exact cons_sim_normal ok.over hn hx hb hQ
      · exact cons_sim_normal ok.over hn hx hb (guard_popped hc Q ▸ hQ)
    · cases may with
      | false => exact absurd hj (ok.noJump rfl _ j _)
      | true => cases hr; exact cons_sim_jump hj hx hb Q

/-- The sequence cases of the interface. -/
theorem seqCases (C : Contract) : SeqCases C := ⟨@ProgOk.nil C, fun _ _ => @ProgOk.cons C _ _ _ _ _⟩

end XLower

end Solidity

/-- info: 'Solidity.XLower.ProgOk.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.ProgOk.nil
/-- info: 'Solidity.XLower.ProgOk.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.ProgOk.cons
/-- info: 'Solidity.XLower.seqCases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XLower.seqCases
