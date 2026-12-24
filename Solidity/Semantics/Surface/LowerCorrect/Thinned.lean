import Solidity.Semantics.CallbackUnwk

/-!
# Runs from a thinned state

Helpers for the proof plan of `LowerLoopsCorrect`
(`docs/audits/one-source-semantics.md`) that do not mention the surface layer.
The target of the loop lowering runs in a context `Δ` with more locals than
the source's `Γ`; for `h : Thin Γ Δ`, the source state of a target state `σ`
is `σ.thin h`, and the locals `h` drops hold `TEnv.off h σ.env`.  The lemmas
of `Semantics/RunWk.lean` start from a source state lifted (`State.lift`);
these start from any target state.

* Scope ends: `TEnv.thin_drop`, `State.thin_drop`.
* Weakened runs: `Stmt.run_thin`, `Prog.run_thin`; `State.thin_lift`,
  `Out.thin`, `TWkRel.iff_thin`.  The value form, `(v.wk h).evalT σ =
  v.evalT (σ.thin h)`, is `CallbackUnwk.val_thin`.
* Dropped positions: `Thin.Drops`, `Thin.Drops.wk_ne`, `Thin.Drops.or_wk`,
  `Thin.Drops.ext`, `Thin.Drops.trans`, `Thin.Drops.trans_wk`.
* A dropped local set: `State.get_setLocal`, `State.get_setLocal_ne`,
  `TEnv.thin_set`, `State.thin_setLocal`, `TRun.assignLocal_ok`.
* A dropped local over a weakened run: `TEnv.get_congr_off`,
  `TWkRel.get_dropped`, `Stmt.run_dropped`, `Prog.run_dropped`.
* Heap growth over a sequence: `Out.cat_assoc`, `Out.lift_cat`, `TWkRel.cat`,
  `TWkRel.seq_thin`.
-/

namespace Solidity

variable {C : Contract} {Γ Δ : Ctx}

/-! ## A scope's end, thinned -/

/-- Popping a scope's locals commutes with thinning. -/
theorem TEnv.thin_drop {H : HTy} {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {h : Thin Γ Δ} {e' : Ext Δ Δ'}
    {h' : Thin Γ' Δ'} (ho : Thin.Over e h e' h') (d : TEnv C H Δ') :
    TEnv.thin h (TEnv.drop e' d) = TEnv.drop e (TEnv.thin h' d) := by
  have hd := (ho.tenv (TEnv.thin h' d) d).1
  rw [TEnv.put_thin] at hd
  rw [hd, TEnv.thin_put]

theorem State.thin_drop {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {h : Thin Γ Δ} {e' : Ext Δ Δ'}
    {h' : Thin Γ' Δ'} (ho : Thin.Over e h e' h') (σ : State C Δ') :
    (σ.drop e').thin h = (σ.thin h').drop e := by
  simp only [State.thin, State.drop, State.withEnv, TEnv.thin_drop ho]

/-! ## Weakened runs from a target state -/

/-- A lifted state, thinned, is the state (`State.lift_thin`'s converse). -/
theorem State.thin_lift (h : Thin Γ Δ) (τ : State C Γ) (d : TEnv C τ.H Δ) :
    (τ.lift h d).thin h = τ := by
  simp only [State.lift, State.thin, State.withEnv, TEnv.thin_put]

/-- **A weakened statement, run from `σ`**, does what the statement does from
`σ.thin h`, and keeps the locals `h` drops. -/
theorem Stmt.run_thin {Γ' : Ctx} (s : Stmt C Γ Γ') (h : Thin Γ Δ) (σ : State C Δ) :
    TWkRel (s.wk h).2.1 (TEnv.off h σ.env) (s.run (σ.thin h)) ((s.wk h).2.2.run σ) := by
  have hr := Stmt.run_wk s h (σ.thin h) σ.env
  dsimp only [State.lift, State.thin, State.withEnv] at hr
  rwa [TEnv.put_thin] at hr

/-- **A weakened sequence, run from `σ`** (`Stmt.run_thin`). -/
theorem Prog.run_thin {Γ' : Ctx} (P : Prog C Γ Γ') (h : Thin Γ Δ) (σ : State C Δ) :
    TWkRel (P.wk h).2.1 (TEnv.off h σ.env) (P.run (σ.thin h)) ((P.wk h).2.2.run σ) := by
  have hr := Prog.run_wk P h (σ.thin h) σ.env
  dsimp only [State.lift, State.thin, State.withEnv] at hr
  rwa [TEnv.put_thin] at hr

/-- An outcome's state, thinned. -/
def Out.thin (h : Thin Γ Δ) {H : HTy} (b : Out C H Δ) : Out C H Γ := ⟨b.st.thin h, b.ext⟩

/-- `TWkRel` read from the target: the source outcome is the target's
thinned, and the target's dropped locals hold `o`, weakened. -/
theorem TWkRel.iff_thin {h : Thin Γ Δ} {H : HTy} {o : List ((t : LTy) × t.TDenote C H)}
    {r₀ : TRes (Out C H Γ)} {r : TRes (Out C H Δ)} :
    TWkRel h o r₀ r ↔
      r.map (Out.thin h) = r₀ ∧ ∀ b, r = .ok b → TEnv.off h b.st.env = offWk b.ext o := by
  constructor
  · intro hr
    cases r₀ with
    | error e => cases r with
      | error e' => cases hr; exact ⟨rfl, fun _ he => by cases he⟩
      | ok => cases hr
    | ok a => cases r with
      | error => cases hr
      | ok b =>
        obtain ⟨d, hd, rfl⟩ := hr
        refine ⟨congrArg Except.ok ?_, ?_⟩
        · simp only [Out.thin, State.thin_lift]
        · rintro _ ⟨⟩
          exact (TEnv.off_put h a.st.env d).trans hd
  · rintro ⟨rfl, ho⟩
    cases r with
    | error => rfl
    | ok b =>
      refine ⟨b.st.env, ho b rfl, ?_⟩
      show b = ⟨(b.st.thin h).lift h b.st.env, b.ext⟩
      simp only [State.lift_thin]

/-! ## The positions a thinning drops -/

/-- `h.Drops i`: the thinning `h : Thin Γ Δ` drops the local `i` of `Δ`. -/
inductive Thin.Drops : {Γ Δ : Ctx} → Thin Γ Δ → {t : LTy} → Idx Δ t → Prop
  | here {Γ Δ : Ctx} {t : LTy} {h : Thin Γ Δ} : Thin.Drops (.drop (t := t) h) .here
  | keep {Γ Δ : Ctx} {t u : LTy} {h : Thin Γ Δ} {i : Idx Δ t} :
      Thin.Drops h i → Thin.Drops (.keep (t := u) h) (.there i)
  | drop {Γ Δ : Ctx} {t u : LTy} {h : Thin Γ Δ} {i : Idx Δ t} :
      Thin.Drops h i → Thin.Drops (.drop (t := u) h) (.there i)

namespace Thin.Drops

variable {t : LTy}

/-- A dropped position is no weakened one. -/
theorem wk_ne {h : Thin Γ Δ} {i : Idx Δ t} (hi : h.Drops i) {u : LTy} (j : Idx Γ u) :
    (j.wk h).toNat ≠ i.toNat := by
  induction hi with
  | here => exact Nat.succ_ne_zero _
  | keep _ ih =>
    cases j with
    | here => exact (Nat.succ_ne_zero _).symm
    | there j => exact fun he => ih j (Nat.succ.inj he)
  | drop _ ih => exact fun he => ih j (Nat.succ.inj he)

/-- Every position is dropped or a weakened one. -/
theorem or_wk : {Γ Δ : Ctx} → (h : Thin Γ Δ) → (i : Idx Δ t) →
    h.Drops i ∨ ∃ j : Idx Γ t, j.wk h = i
  | _, _, .refl, i => .inr ⟨i, Idx.wk_refl i⟩
  | _, _, .keep _, .here => .inr ⟨.here, rfl⟩
  | _, _, .keep h, .there i =>
    (or_wk h i).imp .keep fun ⟨j, hj⟩ => ⟨.there j, congrArg Idx.there hj⟩
  | _, _, .drop _, .here => .inl .here
  | _, _, .drop h, .there i =>
    (or_wk h i).imp .drop fun ⟨j, hj⟩ => ⟨j, congrArg Idx.there hj⟩

/-- A dropped position stays dropped inside a scope. -/
theorem ext {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {h : Thin Γ Δ} {e' : Ext Δ Δ'} {h' : Thin Γ' Δ'}
    (ho : Thin.Over e h e' h') {i : Idx Δ t} (hi : h.Drops i) : h'.Drops (i.ext e') := by
  induction ho with
  | refl => exact hi
  | push _ ih => exact .keep (ih hi)

/-- What the second of two thinnings drops, both do. -/
theorem trans {Ε : Ctx} (h : Thin Γ Δ) {k : Thin Δ Ε} {i : Idx Ε t} (hi : k.Drops i) :
    (h.trans k).Drops i := by
  induction hi generalizing Γ with
  | here => rw [Thin.trans]; exact .here
  | drop _ ih => rw [Thin.trans]; exact .drop (ih h)
  | keep hi ih =>
    cases h with
    | refl => exact .keep hi
    | keep h => exact .keep (ih h)
    | drop h => exact .drop (ih h)

/-- What the first of two thinnings drops, both do. -/
theorem trans_wk {Ε : Ctx} {h : Thin Γ Δ} {i : Idx Δ t} (hi : h.Drops i) (k : Thin Δ Ε) :
    (h.trans k).Drops (i.wk k) := by
  induction k generalizing Γ with
  | refl => rwa [Thin.trans, Idx.wk_refl]
  | drop k ih => rw [Thin.trans]; exact .drop (ih hi)
  | keep k ih =>
    cases hi with
    | here => exact .here
    | keep hi => exact .keep (ih hi)
    | drop hi => exact .drop (ih hi)

end Thin.Drops

/-! ## A dropped local, set -/

/-- A local just set reads the value set. -/
theorem State.get_setLocal {t : LTy} (σ : State C Γ) (i : Idx Γ t) (v : t.TDenote C σ.H) :
    TEnv.get i (σ.setLocal i v).env = v :=
  TEnv.get_set i v σ.env

/-- Every other local reads as before. -/
theorem State.get_setLocal_ne {t u : LTy} (σ : State C Γ) (i : Idx Γ t) (j : Idx Γ u)
    (v : t.TDenote C σ.H) (hij : i.toNat ≠ j.toNat) :
    TEnv.get j (σ.setLocal i v).env = TEnv.get j σ.env :=
  TEnv.get_set_ne i j v σ.env hij

/-- Setting a dropped local changes no kept one. -/
theorem TEnv.thin_set {H : HTy} {h : Thin Γ Δ} {t : LTy} {i : Idx Δ t} (hi : h.Drops i)
    (v : t.TDenote C H) (d : TEnv C H Δ) : TEnv.thin h (TEnv.set i v d) = TEnv.thin h d := by
  induction hi with
  | here => rfl
  | keep _ ih => exact congrArg (Prod.mk _) (ih v d.2)
  | drop _ ih => exact ih v d.2

theorem State.thin_setLocal {h : Thin Γ Δ} {t : LTy} {i : Idx Δ t} (hi : h.Drops i)
    (σ : State C Δ) (v : t.TDenote C σ.H) : (σ.setLocal i v).thin h = σ.thin h := by
  simp only [State.thin, State.setLocal, State.withEnv, TEnv.thin_set hi]

/-- An assignment of a value that evaluates sets the local, and nothing else. -/
theorem TRun.assignLocal_ok {p : PrimTy} (i : Idx Γ (.val p)) {r : Val C Γ p} {σ : State C Γ}
    {v : p.Denote} (hv : r.evalT σ = .ok v) :
    TRun.assignLocal i r σ = .ok ⟨σ.setLocal i v, List.prefix_refl _⟩ := by
  simp only [TRun.assignLocal, hv]
  rfl

/-! ## A dropped local, over a weakened run -/

/-- A dropped local is read from what the dropped positions hold. -/
theorem TEnv.get_congr_off {H : HTy} {h : Thin Γ Δ} {t : LTy} {i : Idx Δ t} (hi : h.Drops i)
    {d d' : TEnv C H Δ} (hd : TEnv.off h d = TEnv.off h d') : TEnv.get i d = TEnv.get i d' := by
  induction hi with
  | here => exact eq_of_heq (Sigma.mk.inj (List.cons.inj hd).1).2
  | keep _ ih => exact ih hd
  | drop _ ih => exact ih (List.cons.inj hd).2

/-- Related outcomes keep a dropped local, weakened along the heap's growth;
read inside the scope (`e'`) the run may have opened. -/
theorem TWkRel.get_dropped {H : HTy} {Γ' Δ' : Ctx} {e : Ext Γ Γ'} {h : Thin Γ Δ} {e' : Ext Δ Δ'}
    {h' : Thin Γ' Δ'} (ho : Thin.Over e h e' h') {t : LTy} {i : Idx Δ t} (hi : h.Drops i)
    {d : TEnv C H Δ} {r₀ : TRes (Out C H Γ')} {b : Out C H Δ'}
    (hr : TWkRel h' (TEnv.off h d) r₀ (.ok b)) :
    TEnv.get (i.ext e') b.st.env = LTy.TDenote.wk b.ext t (TEnv.get i d) := by
  rw [TEnv.get_ext_drop, ← TEnv.get_wk]
  apply TEnv.get_congr_off hi
  rw [(ho.tenv (TEnv.thin h' b.st.env) b.st.env).2, TEnv.off_wk]
  exact (TWkRel.iff_thin.1 hr).2 b rfl

/-- **A weakened statement leaves every dropped local at its value.** -/
theorem Stmt.run_dropped {Γ' : Ctx} (s : Stmt C Γ Γ') {h : Thin Γ Δ} {t : LTy} {i : Idx Δ t}
    (hi : h.Drops i) {σ : State C Δ} {b : Out C σ.H (s.wk h).1}
    (hr : (s.wk h).2.2.run σ = .ok b) :
    TEnv.get (i.ext (s.wk h).2.2.ext) b.st.env = LTy.TDenote.wk b.ext t (TEnv.get i σ.env) :=
  TWkRel.get_dropped (Stmt.wk_over h s) hi (hr ▸ Stmt.run_thin s h σ)

/-- **A weakened sequence leaves every dropped local at its value.** -/
theorem Prog.run_dropped {Γ' : Ctx} (P : Prog C Γ Γ') {h : Thin Γ Δ} {t : LTy} {i : Idx Δ t}
    (hi : h.Drops i) {σ : State C Δ} {b : Out C σ.H (P.wk h).1}
    (hr : (P.wk h).2.2.run σ = .ok b) :
    TEnv.get (i.ext (P.wk h).2.2.ext) b.st.env = LTy.TDenote.wk b.ext t (TEnv.get i σ.env) :=
  TWkRel.get_dropped (Prog.wk_over P h) hi (hr ▸ Prog.run_thin P h σ)

/-- At a primitive type the weakening is the identity: a Boolean flag on top
of the context, set and then left behind by a weakened program. -/
example (P : Prog C Γ Γ) (σ : State C (.val .bool :: Γ)) (v : Bool)
    {b : Out C σ.H (P.wk (.drop (t := .val .bool) .refl)).1}
    (hr : (P.wk (.drop .refl)).2.2.run (σ.setLocal .here v) = .ok b) :
    TEnv.get (Idx.here.ext (P.wk (.drop .refl)).2.2.ext) b.st.env = v :=
  Prog.run_dropped P .here hr

/-! ## Heap growth over a sequence -/

section Seq

variable {H : HTy} {Γ₁ Γ₂ Γ₃ Δ₁ Δ₂ : Ctx}

theorem Out.cat_assoc (a : Out C H Γ₁) (b : Out C a.st.H Γ₂) (c : Out C b.st.H Γ₃) :
    Out.cat (Out.cat a b) c = Out.cat a (Out.cat b c) := rfl

/-- The background of a second lifted outcome is the first's, weakened along
the first's growth. -/
theorem Out.lift_cat (h : Thin Γ Δ) (d : TEnv C H Δ) (a : Out C H Γ) (b : Out C a.st.H Γ) :
    Out.lift h d (Out.cat a b) = Out.cat (Out.lift h d a) (Out.lift h (TEnv.wk a.ext Δ d) b) := by
  simp only [Out.lift, Out.cat, TEnv.wk_trans]

/-- Related outcomes after a first related pair, `a` and its lift over `d`:
the two growths compose (`TWkRel.dropCat` with no scope to end). -/
theorem TWkRel.cat {h₁ : Thin Γ₁ Δ₁} {h₂ : Thin Γ₂ Δ₂} (a : Out C H Γ₁) (d : TEnv C a.st.H Δ₁)
    {o : List ((t : LTy) × t.TDenote C H)} (hd : TEnv.off h₁ d = offWk a.ext o)
    {X : TRes (Out C a.st.H Γ₂)} {Y : TRes (Out C a.st.H Δ₂)}
    (hr : TWkRel h₂ (TEnv.off h₁ d) X Y) :
    TWkRel h₂ o (X.map (Out.cat a))
      (Y.map (Out.cat (⟨a.st.lift h₁ d, a.ext⟩ : Out C H Δ₁))) :=
  TWkRel.dropCat (.refl h₂) a (hd ▸ hr)

/-- **Two related runs in sequence, from a target state**: the second need be
related only from the states the first ends in (`TWkRel.seq` asks it from
every lifted state). -/
theorem TWkRel.seq_thin {h : Thin Γ Δ} {h₁ : Thin Γ₁ Δ₁} {h₂ : Thin Γ₂ Δ₂} {σ : State C Δ}
    {o : List ((t : LTy) × t.TDenote C σ.H)} {F : TStep C Γ Γ₁} {G : TStep C Δ Δ₁}
    {f : TStep C Γ₁ Γ₂} {g : TStep C Δ₁ Δ₂} (hr : TWkRel h₁ o (F (σ.thin h)) (G σ))
    (hfg : ∀ b, G σ = .ok b →
      TWkRel h₂ (TEnv.off h₁ b.st.env) (f (b.st.thin h₁)) (g b.st)) :
    TWkRel h₂ o (TRun.seq F f (σ.thin h)) (TRun.seq G g σ) := by
  unfold TRun.seq
  generalize F (σ.thin h) = r₀ at hr ⊢
  generalize G σ = r at hr hfg ⊢
  cases r₀ with
  | error e => cases r with
    | error e' => exact hr
    | ok => cases hr
  | ok a => cases r with
    | error => cases hr
    | ok b =>
      obtain ⟨d, hd, rfl⟩ := hr
      have h2 := hfg _ rfl
      dsimp only [State.lift, State.thin, State.withEnv] at h2
      rw [TEnv.thin_put, TEnv.off_put] at h2
      exact TWkRel.cat a d hd h2

end Seq

end Solidity

/-- info: 'Solidity.TEnv.thin_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.TEnv.thin_drop
/-- info: 'Solidity.State.thin_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.thin_drop
/-- info: 'Solidity.State.thin_lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.thin_lift
/-- info: 'Solidity.Stmt.run_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Stmt.run_thin
/-- info: 'Solidity.Prog.run_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Prog.run_thin
/-- info: 'Solidity.TWkRel.iff_thin' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.TWkRel.iff_thin
/-- info: 'Solidity.Thin.Drops.wk_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Thin.Drops.wk_ne
/-- info: 'Solidity.Thin.Drops.or_wk' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Thin.Drops.or_wk
/-- info: 'Solidity.Thin.Drops.ext' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Thin.Drops.ext
/-- info: 'Solidity.Thin.Drops.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Thin.Drops.trans
/-- info: 'Solidity.Thin.Drops.trans_wk' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Thin.Drops.trans_wk
/-- info: 'Solidity.State.get_setLocal' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.get_setLocal
/-- info: 'Solidity.State.get_setLocal_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.get_setLocal_ne
/-- info: 'Solidity.TEnv.thin_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.TEnv.thin_set
/-- info: 'Solidity.State.thin_setLocal' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.thin_setLocal
/-- info: 'Solidity.TRun.assignLocal_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TRun.assignLocal_ok
/-- info: 'Solidity.TEnv.get_congr_off' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.TEnv.get_congr_off
/-- info: 'Solidity.TWkRel.get_dropped' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.TWkRel.get_dropped
/-- info: 'Solidity.Stmt.run_dropped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Stmt.run_dropped
/-- info: 'Solidity.Prog.run_dropped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Prog.run_dropped
/-- info: 'Solidity.Out.cat_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Out.cat_assoc
/-- info: 'Solidity.Out.lift_cat' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Out.lift_cat
/-- info: 'Solidity.TWkRel.cat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TWkRel.cat
/-- info: 'Solidity.TWkRel.seq_thin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TWkRel.seq_thin
