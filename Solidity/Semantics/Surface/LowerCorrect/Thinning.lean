import Solidity.Semantics.RunWk

/-!
# The hidden locals of a lowered loop: thinning and dropping

A lowered loop runs over a context `Δ` that holds the source's `Γ` and the
flags the lowering declares, related by a thinning `h : Thin Γ Δ`.  This file
restates the weakening lemmas of `Semantics/RunWk.lean` from the state of `Δ`:
its thinned state `State.thin h` is the source's, what `h` drops
(`TEnv.off h`) is hidden.  It knows no surface syntax.

* Scope ends: `State.thin_drop`, `Out.thin_drop` (under `Thin.Over`).
* Weakened syntax: `Val.evalT_of_thin`, `Stmt.run_thin`, `Prog.run_thin`, and
  after a run that grew the heap `Stmt.run_thin_cat`, `Prog.run_thin_cat`.
* Locals set: `State.get_setLocal_all`, `State.thin_setLocal`.
* Outcomes: `Out.map_thin_error` (halts), `Out.map_thin_cat`, `Out.Hides.cat`
  (heap growth), `TRun.thin_seq`, `TRun.hides_seq` (sequencing).
-/

namespace Solidity

variable {C : Contract} {Γ Δ : Ctx} {H : HTy}

/-! ## Dropping a scope's locals -/

theorem TEnv.thin_drop {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {h : Thin Γ Δ} {e' : Ext Δ Δ'}
    {h' : Thin Γ' Δ'} (ho : Thin.Over e h e' h') (d : TEnv C H Δ') :
    TEnv.thin h (TEnv.drop e' d) = TEnv.drop e (TEnv.thin h' d) := by
  have hd := (ho.tenv (TEnv.thin h' d) d).1
  rw [TEnv.put_thin] at hd
  rw [hd, TEnv.thin_put]

/-- **A scope's end commutes with thinning.** -/
theorem State.thin_drop {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {h : Thin Γ Δ} {e' : Ext Δ Δ'}
    {h' : Thin Γ' Δ'} (ho : Thin.Over e h e' h') (σ : State C Δ') :
    (σ.drop e').thin h = (σ.thin h').drop e := by
  simp only [State.thin, State.drop, State.withEnv, TEnv.thin_drop ho]

/-! ## Outcomes thinned -/

/-- An outcome's state thinned. -/
def Out.thin (h : Thin Γ Δ) (b : Out C H Δ) : Out C H Γ := ⟨b.st.thin h, b.ext⟩

/-- The locals `h` drops hold `o` in an outcome, weakened along the heap it
grew. -/
def Out.Hides (h : Thin Γ Δ) (o : List ((t : LTy) × t.TDenote C H)) (b : Out C H Δ) : Prop :=
  TEnv.off h b.st.env = offWk b.ext o

theorem Out.thin_drop {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {h : Thin Γ Δ} {e' : Ext Δ Δ'}
    {h' : Thin Γ' Δ'} (ho : Thin.Over e h e' h') (b : Out C H Δ') :
    (b.drop e').thin h = (b.thin h').drop e := by
  simp only [Out.thin, Out.drop, State.thin_drop ho]

/-- What a scope hides, it hides after its end. -/
theorem Out.Hides.drop {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {h : Thin Γ Δ} {e' : Ext Δ Δ'}
    {h' : Thin Γ' Δ'} (ho : Thin.Over e h e' h') {o : List ((t : LTy) × t.TDenote C H)}
    {b : Out C H Δ'} (hb : b.Hides h' o) : (b.drop e').Hides h o :=
  (ho.tenv (TEnv.thin h' b.st.env) b.st.env).2.trans hb

/-- Thinning keeps every halt, and makes none. -/
theorem Out.map_thin_error (h : Thin Γ Δ) {r : TRes (Out C H Δ)} {e : THalt} :
    r.map (Out.thin h) = .error e ↔ r = .error e := by
  cases r with
  | error =>
    exact ⟨fun hr => congrArg _ (Except.error.inj hr), fun hr => congrArg _ (Except.error.inj hr)⟩
  | ok => exact ⟨nofun, nofun⟩

/-- **`TWkRel`, read from the weakened side**: the thinned outcome is the
original's, and the dropped locals hold what they held. -/
theorem TWkRel.iff_thin {h : Thin Γ Δ} {o : List ((t : LTy) × t.TDenote C H)}
    {r₀ : TRes (Out C H Γ)} {r : TRes (Out C H Δ)} :
    TWkRel h o r₀ r ↔ r.map (Out.thin h) = r₀ ∧ ∀ b, r = .ok b → b.Hides h o := by
  constructor
  · intro hr
    cases r₀ with
    | error => cases r with
      | error => cases hr; exact ⟨rfl, fun _ hb => nomatch hb⟩
      | ok => cases hr
    | ok a => cases r with
      | error => cases hr
      | ok b =>
        obtain ⟨d, hd, rfl⟩ := hr
        refine ⟨?_, fun b hb => ?_⟩
        · show Except.ok (⟨(a.st.lift h d).thin h, a.ext⟩ : Out C H Γ) = .ok a
          simp only [State.thin, State.lift, State.withEnv, TEnv.thin_put]
        · cases hb
          exact (TEnv.off_put h a.st.env d).trans hd
  · rintro ⟨rfl, hh⟩
    cases r with
    | error => rfl
    | ok b =>
      refine ⟨b.st.env, hh b rfl, ?_⟩
      show b = ⟨(b.st.thin h).lift h b.st.env, b.ext⟩
      simp only [State.lift_thin]

/-! ### Over a grown heap -/

/-- **Thinning composes with heap growth**: an outcome run after `b`, thinned,
is the thinned outcome after `b`'s thinned state; a halt stays that halt. -/
theorem Out.map_thin_cat {Γ₁ Δ₁ : Ctx} (h : Thin Γ Δ) (h₁ : Thin Γ₁ Δ₁) (b : Out C H Δ)
    (r : TRes (Out C b.st.H Δ₁)) :
    (r.map fun o => (⟨o.st, b.ext.trans o.ext⟩ : Out C H Δ₁)).map (Out.thin h₁) =
      (r.map (Out.thin h₁)).map fun o => (⟨o.st, (b.thin h).ext.trans o.ext⟩ : Out C H Γ₁) := by
  cases r <;> rfl

/-- What two runs in a row hide. -/
theorem Out.Hides.cat {Γ₁ Δ₁ : Ctx} {h : Thin Γ Δ} {h₁ : Thin Γ₁ Δ₁}
    {o : List ((t : LTy) × t.TDenote C H)} {b : Out C H Δ} (hb : b.Hides h o)
    {c : Out C b.st.H Δ₁} (hc : c.Hides h₁ (TEnv.off h b.st.env)) :
    Out.Hides h₁ o (⟨c.st, b.ext.trans c.ext⟩ : Out C H Δ₁) := by
  unfold Out.Hides at hb hc ⊢
  rw [hc, hb, offWk_trans]

/-- Thinning commutes with adopting a grown heap. -/
theorem State.thin_adopt {α : HTy → Type} (h : Thin Γ Δ) (σ : State C Δ) (g : Grown σ.H α) :
    (σ.adopt g).1.thin h = ((σ.thin h).adopt g).1 := by
  simp only [State.adopt, State.thin, State.withEnv, TEnv.thin_wk]

/-! ### In sequence -/

/-- **Thinning composes with sequencing**, a halt of either half included; the
second half is asked only at the states the first one reaches. -/
theorem TRun.thin_seq {Γ₁ Γ₂ Δ₁ Δ₂ : Ctx} {h : Thin Γ Δ} {h₁ : Thin Γ₁ Δ₁} {h₂ : Thin Γ₂ Δ₂}
    {F : TStep C Δ Δ₁} {G : TStep C Δ₁ Δ₂} {f : TStep C Γ Γ₁} {g : TStep C Γ₁ Γ₂} {σ : State C Δ}
    (hF : (F σ).map (Out.thin h₁) = f (σ.thin h))
    (hG : ∀ b, F σ = .ok b → (G b.st).map (Out.thin h₂) = g (b.st.thin h₁)) :
    (TRun.seq F G σ).map (Out.thin h₂) = TRun.seq f g (σ.thin h) := by
  unfold TRun.seq
  rw [← hF]
  cases hb : F σ with
  | error => rfl
  | ok b => exact (Out.map_thin_cat h₁ h₂ b (G b.st)).trans (congrArg _ (hG b hb))

/-- A sequence hides what both halves hide. -/
theorem TRun.hides_seq {Γ₁ Γ₂ Δ₁ Δ₂ : Ctx} {h : Thin Γ Δ} {h₁ : Thin Γ₁ Δ₁} {h₂ : Thin Γ₂ Δ₂}
    {F : TStep C Δ Δ₁} {G : TStep C Δ₁ Δ₂} {σ : State C Δ}
    (hF : ∀ b, F σ = .ok b → b.Hides h₁ (TEnv.off h σ.env))
    (hG : ∀ b, F σ = .ok b → ∀ c, G b.st = .ok c → c.Hides h₂ (TEnv.off h₁ b.st.env)) :
    ∀ c, TRun.seq F G σ = .ok c → c.Hides h₂ (TEnv.off h σ.env) := by
  intro c hc
  unfold TRun.seq at hc
  cases hb : F σ with
  | error => rw [hb] at hc; cases hc
  | ok b =>
    rw [hb] at hc
    dsimp only at hc
    cases hg : G b.st with
    | error => rw [hg] at hc; cases hc
    | ok c' =>
      rw [hg] at hc
      cases hc
      exact (hF b hb).cat (hG b hb c' hg)

/-! ## Weakened syntax, run from the thinned state -/

/-- **A weakened value is the value** at the state the target's thins to. -/
theorem Val.evalT_of_thin {h : Thin Γ Δ} {σt : State C Δ} {σ : State C Γ} (hσ : σt.thin h = σ)
    {p : PrimTy} (v : Val C Γ p) : (v.wk h).evalT σt = v.evalT σ := by
  subst hσ
  have hv := Val.evalT_wk h (σt.thin h) σt.env v
  rwa [State.lift_thin] at hv

/-- **A weakened statement runs as the statement** from the thinned state, its
outcome thinned, and leaves the hidden locals. -/
theorem Stmt.run_thin {Γ' : Ctx} (s : Stmt C Γ Γ') (h : Thin Γ Δ) (σt : State C Δ) :
    ((s.wk h).2.2.run σt).map (Out.thin (s.wk h).2.1) = s.run (σt.thin h) ∧
      ∀ b, (s.wk h).2.2.run σt = .ok b → b.Hides (s.wk h).2.1 (TEnv.off h σt.env) := by
  have hr := Stmt.run_wk s h (σt.thin h) σt.env
  dsimp only [State.lift, State.thin, State.withEnv] at hr
  rw [TEnv.put_thin] at hr
  exact TWkRel.iff_thin.1 hr

/-- **A weakened sequence runs as the sequence** from the thinned state, its
outcome thinned, and leaves the hidden locals. -/
theorem Prog.run_thin {Γ' : Ctx} (P : Prog C Γ Γ') (h : Thin Γ Δ) (σt : State C Δ) :
    ((P.wk h).2.2.run σt).map (Out.thin (P.wk h).2.1) = P.run (σt.thin h) ∧
      ∀ b, (P.wk h).2.2.run σt = .ok b → b.Hides (P.wk h).2.1 (TEnv.off h σt.env) := by
  have hr := Prog.run_wk P h (σt.thin h) σt.env
  dsimp only [State.lift, State.thin, State.withEnv] at hr
  rw [TEnv.put_thin] at hr
  exact TWkRel.iff_thin.1 hr

/-- `Stmt.run_thin` after two outcomes one of which thins to the other, the
heap they grew carried. -/
theorem Stmt.run_thin_cat {Γ' : Ctx} (s : Stmt C Γ Γ') {h : Thin Γ Δ} {b : Out C H Δ}
    {a : Out C H Γ} (hb : b.thin h = a) :
    (((s.wk h).2.2.run b.st).map fun o => (⟨o.st, b.ext.trans o.ext⟩ : Out C H _)).map
        (Out.thin (s.wk h).2.1) =
      (s.run a.st).map fun o => ⟨o.st, a.ext.trans o.ext⟩ := by
  subst hb
  rw [Out.map_thin_cat h, (Stmt.run_thin s h b.st).1]
  rfl

/-- `Prog.run_thin` after two outcomes one of which thins to the other, the
heap they grew carried. -/
theorem Prog.run_thin_cat {Γ' : Ctx} (P : Prog C Γ Γ') {h : Thin Γ Δ} {b : Out C H Δ}
    {a : Out C H Γ} (hb : b.thin h = a) :
    (((P.wk h).2.2.run b.st).map fun o => (⟨o.st, b.ext.trans o.ext⟩ : Out C H _)).map
        (Out.thin (P.wk h).2.1) =
      (P.run a.st).map fun o => ⟨o.st, a.ext.trans o.ext⟩ := by
  subst hb
  rw [Out.map_thin_cat h, (Prog.run_thin P h b.st).1]
  rfl

/-! ## Setting a hidden local -/

/-- `h` drops the local `i`: no local of `Γ` is read there. -/
def Thin.Drops (h : Thin Γ Δ) {t : LTy} (i : Idx Δ t) : Prop := ∀ j : Idx Γ t, j.wk h ≠ i

namespace Thin.Drops

theorem here {t : LTy} (h : Thin Γ Δ) : (Thin.drop (t := t) h).Drops .here :=
  fun _ hj => nomatch hj

theorem drop {t u : LTy} {h : Thin Γ Δ} {i : Idx Δ t} (hi : h.Drops i) :
    (Thin.drop (t := u) h).Drops i.there := fun j hj => hi j (Idx.there.inj hj)

theorem keep {t u : LTy} {h : Thin Γ Δ} {i : Idx Δ t} (hi : h.Drops i) :
    (Thin.keep (t := u) h).Drops i.there
  | .here, hj => nomatch hj
  | .there j, hj => hi j (Idx.there.inj hj)

/-- A hidden local is hidden in every scope inside. -/
theorem over {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {h : Thin Γ Δ} {e' : Ext Δ Δ'} {h' : Thin Γ' Δ'}
    (ho : Thin.Over e h e' h') {t : LTy} {i : Idx Δ t} (hi : h.Drops i) : h'.Drops (i.ext e') := by
  induction ho with
  | refl => exact hi
  | push _ ih => exact (ih hi).keep

end Thin.Drops

theorem TEnv.thin_set {t : LTy} : {Γ Δ : Ctx} → (h : Thin Γ Δ) → (i : Idx Δ t) → h.Drops i →
    (v : t.TDenote C H) → (d : TEnv C H Δ) → TEnv.thin h (TEnv.set i v d) = TEnv.thin h d
  | _, _, .refl, i, hi, _, _ => absurd (Idx.wk_refl i) (hi i)
  | _, _, .keep _, .here, hi, _, _ => absurd rfl (hi .here)
  | _, _, .keep h, .there i, hi, v, d =>
    congrArg (Prod.mk d.1) (thin_set h i (fun j hj => hi j.there (congrArg _ hj)) v d.2)
  | _, _, .drop _, .here, _, _, _ => rfl
  | _, _, .drop h, .there i, hi, v, d =>
    thin_set h i (fun j hj => hi j (congrArg _ hj)) v d.2

/-- **Setting a hidden local leaves the thinned state.** -/
theorem State.thin_setLocal {h : Thin Γ Δ} {t : LTy} {i : Idx Δ t} (hi : h.Drops i)
    (σ : State C Δ) (v : t.TDenote C σ.H) : (σ.setLocal i v).thin h = σ.thin h := by
  simp only [State.setLocal, State.thin, State.withEnv, TEnv.thin_set h i hi]

/-- The thinning that keeps one local, at `here`. -/
theorem Idx.exists_only {t : LTy} : {Δ : Ctx} → (i : Idx Δ t) →
    ∃ k : Thin [t] Δ, Idx.here.wk k = i
  | t :: Δ, .here =>
    have none : (Δ : Ctx) → Nonempty (Thin [] Δ) :=
      fun Δ => Δ.rec ⟨.refl⟩ fun _ _ ⟨k⟩ => ⟨.drop k⟩
    (none Δ).elim fun k => ⟨.keep k, rfl⟩
  | _ :: _, .there i => (exists_only i).elim fun k hk => ⟨.drop k, congrArg _ hk⟩

/-- **Every local after `setLocal`**: the one set holds the value, and every
other one, hidden or kept, what it held. -/
theorem State.get_setLocal_all {t : LTy} (σ : State C Δ) (i : Idx Δ t) (v : t.TDenote C σ.H) :
    TEnv.get i (σ.setLocal i v).env = v ∧
      ∀ {u : LTy} (j : Idx Δ u), j.toNat ≠ i.toNat →
        TEnv.get j (σ.setLocal i v).env = TEnv.get j σ.env := by
  constructor
  · obtain ⟨k, rfl⟩ := Idx.exists_only i
    have hs := TEnv.set_put k .here v (TEnv.thin k σ.env) σ.env
    rw [TEnv.put_thin] at hs
    exact (congrArg _ hs).trans (TEnv.get_put k .here _ σ.env)
  · intro u j hj
    obtain ⟨k, rfl⟩ := Idx.exists_only j
    have hk : k.Drops i := fun
      | .here, h => hj (congrArg _ h)
    have hget : ∀ d : TEnv C σ.H Δ, TEnv.get (Idx.here.wk k) d = TEnv.get .here (TEnv.thin k d) :=
      fun d => by simpa only [TEnv.put_thin] using TEnv.get_put k .here (TEnv.thin k d) d
    exact (hget _).trans ((congrArg _ (TEnv.thin_set k i hk v σ.env)).trans (hget _).symm)

/-! ## An instance: one hidden Boolean local -/

namespace HiddenBool

/-- The source holds one `uint`; the target also a flag, on top. -/
def flag : Thin [.val .uint] [.val .bool, .val .uint] := .drop .refl

/-- The target's first state: the flag clear, the `uint` 1. -/
def start (C : Contract) : State C [.val .bool, .val .uint] :=
  (State.init C).withEnv (false, ⟨1, rfl⟩, ())

/-- `x = 7;` -/
def assign (C : Contract) : Prog C [.val .uint] [.val .uint] :=
  .cons (.assignLocal .here (.simple (.lit 7 rfl))) .nil

/-- `x = 7; require(false);` -/
def halt (C : Contract) : Prog C [.val .uint] [.val .uint] :=
  .cons (.assignLocal .here (.simple (.lit 7 rfl))) (.cons (.require (.simple (.bool false))) .nil)

/-- The flag set, the weakened program still runs as the program from the
source's state, and leaves the flag set. -/
example (P : Prog C [.val .uint] [.val .uint]) (σt : State C [.val .bool, .val .uint]) :
    ((P.wk flag).2.2.run (σt.setLocal .here true)).map (Out.thin (P.wk flag).2.1) =
        P.run (σt.thin flag) ∧
      ∀ b, (P.wk flag).2.2.run (σt.setLocal .here true) = .ok b →
        b.Hides (P.wk flag).2.1 [⟨.val .bool, true⟩] :=
  Prog.run_thin P flag (σt.setLocal .here true)

/-- Setting the flag leaves the source's state and its `uint`. -/
example (σt : State C [.val .bool, .val .uint]) (b : Bool) :
    (σt.setLocal .here b).thin flag = σt.thin flag ∧
      TEnv.get (.there .here) (σt.setLocal .here b).env = TEnv.get (.there .here) σt.env :=
  ⟨State.thin_setLocal (Thin.Drops.here _) σt b,
    (State.get_setLocal_all σt .here b).2 _ (by decide)⟩

/-- Computed: `x` is 7 and the flag as set. -/
example : (((assign C).wk flag).2.2.run ((start C).setLocal .here true)).map (·.st.env) =
    .ok (true, ⟨7, rfl⟩, ()) := rfl

example : ((assign C).run ((start C).thin flag)).map (·.st.env) = .ok (⟨7, rfl⟩, ()) := rfl

/-- Computed: the halt on both sides. -/
example : ((halt C).wk flag).2.2.run ((start C).setLocal .here true) = .error .revert ∧
    (halt C).run ((start C).thin flag) = .error .revert := ⟨rfl, rfl⟩

end HiddenBool

end Solidity

/-- info: 'Solidity.State.thin_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.thin_drop
/-- info: 'Solidity.Out.thin_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Out.thin_drop
/-- info: 'Solidity.Out.Hides.drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Out.Hides.drop
/-- info: 'Solidity.Out.map_thin_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Out.map_thin_error
/-- info: 'Solidity.TWkRel.iff_thin' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.TWkRel.iff_thin
/-- info: 'Solidity.Out.map_thin_cat' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Out.map_thin_cat
/-- info: 'Solidity.Out.Hides.cat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Out.Hides.cat
/-- info: 'Solidity.State.thin_adopt' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.thin_adopt
/-- info: 'Solidity.TRun.thin_seq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.TRun.thin_seq
/-- info: 'Solidity.TRun.hides_seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TRun.hides_seq
/-- info: 'Solidity.Val.evalT_of_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Val.evalT_of_thin
/-- info: 'Solidity.Stmt.run_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Stmt.run_thin
/-- info: 'Solidity.Prog.run_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Prog.run_thin
/-- info: 'Solidity.Stmt.run_thin_cat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Stmt.run_thin_cat
/-- info: 'Solidity.Prog.run_thin_cat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Prog.run_thin_cat
/-- info: 'Solidity.Thin.Drops.over' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Thin.Drops.over
/-- info: 'Solidity.State.thin_setLocal' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.thin_setLocal
/-- info: 'Solidity.State.get_setLocal_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.get_setLocal_all
