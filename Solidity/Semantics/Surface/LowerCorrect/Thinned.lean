import Solidity.Semantics.CallbackUnwk
import Solidity.Semantics.Surface.LowerCorrect.Thinning

/-!
# Dropped locals over a weakened run

Further helpers for the proof plan of `LowerLoopsCorrect`
(`docs/audits/one-source-semantics.md`), on top of `Thinning.lean`, which has
the laws of thinned states and outcomes.  This file has the relational form of
its runs, reads one dropped local after a run, and composes `TWkRel` along
heap growth.  It knows no surface syntax.

* Weakened runs, from a target state: `TRun.Thins.rel` (of `Stmt.run_thin` and
  `Prog.run_thin`), `State.thin_lift`.
* Positions: `Idx.wk_inj`; dropped ones, `Thin.Drops.wk_ne`,
  `Thin.Drops.or_wk`, `Thin.Drops.trans`, `Thin.Drops.trans_wk`.
* A local set by an assignment: `TRun.assignLocal_ok`; what it reads and
  leaves is `State.get_setLocal_all` and `State.thin_setLocal`.
* A dropped local over a weakened run: `TEnv.get_congr_off`,
  `TWkRel.get_dropped`, `Stmt.run_dropped`, `Prog.run_dropped`.
* Heap growth over a sequence: `Out.cat_assoc`, `Out.lift_cat`, `TWkRel.cat`,
  `TWkRel.seq_thin`.
-/

namespace Solidity

variable {C : Contract} {Γ Δ : Ctx}

/-! ## Weakened runs from a target state -/

/-- A lifted state, thinned, is the state (`State.lift_thin`'s converse). -/
theorem State.thin_lift (h : Thin Γ Δ) (τ : State C Γ) (d : TEnv C τ.H Δ) :
    (τ.lift h d).thin h = τ := by
  simp only [State.lift, State.thin, State.withEnv, TEnv.thin_put]

/-- **A weakened run from `σ` is related to the run from `σ.thin h`**, over the
locals `h` drops from `σ`. -/
theorem TRun.Thins.rel {Γ' Δ' : Ctx} {h : Thin Γ Δ} {h' : Thin Γ' Δ'} {F : TStep C Δ Δ'}
    {f : TStep C Γ Γ'} (hF : TRun.Thins h h' F f) (σ : State C Δ) :
    TWkRel h' (TEnv.off h σ.env) (f (σ.thin h)) (F σ) :=
  TWkRel.iff_thin.2 (hF σ)

/-! ## The positions a thinning drops -/

theorem Idx.wk_inj {t : LTy} : {Γ Δ : Ctx} → (h : Thin Γ Δ) → {i j : Idx Γ t} →
    i.wk h = j.wk h → i = j
  | _, _, .refl, i, j, he => by rwa [Idx.wk_refl, Idx.wk_refl] at he
  | _, _, .keep _, .here, .here, _ => rfl
  | _, _, .keep h, .there _, .there _, he => congrArg _ (wk_inj h (Idx.there.inj he))
  | _, _, .drop h, _, _, he => wk_inj h (Idx.there.inj he)

namespace Thin.Drops

variable {t : LTy}

/-- A dropped position is no weakened one, of any type. -/
theorem wk_ne : {Γ Δ : Ctx} → {h : Thin Γ Δ} → {i : Idx Δ t} → h.Drops i →
    {u : LTy} → (j : Idx Γ u) → (j.wk h).toNat ≠ i.toNat
  | _, _, .refl, i, hi, _, _ => absurd (Idx.wk_refl i) (hi i)
  | _, _, .keep _, .here, hi, _, _ => absurd rfl (hi .here)
  | _, _, .keep _, .there _, _, _, .here => (Nat.succ_ne_zero _).symm
  | _, _, .keep h, .there i, hi, _, .there j => fun he =>
    wk_ne (h := h) (i := i) (fun j hj => hi j.there (congrArg _ hj)) j (Nat.succ.inj he)
  | _, _, .drop _, .here, _, _, _ => Nat.succ_ne_zero _
  | _, _, .drop h, .there i, hi, _, j => fun he =>
    wk_ne (h := h) (i := i) (fun j hj => hi j (congrArg _ hj)) j (Nat.succ.inj he)

/-- Every position is dropped or a weakened one. -/
theorem or_wk : {Γ Δ : Ctx} → (h : Thin Γ Δ) → (i : Idx Δ t) →
    h.Drops i ∨ ∃ j : Idx Γ t, j.wk h = i
  | _, _, .refl, i => .inr ⟨i, Idx.wk_refl i⟩
  | _, _, .keep _, .here => .inr ⟨.here, rfl⟩
  | _, _, .keep h, .there i =>
    (or_wk h i).imp .keep fun ⟨j, hj⟩ => ⟨.there j, congrArg Idx.there hj⟩
  | _, _, .drop _, .here => .inl (.here _)
  | _, _, .drop h, .there i =>
    (or_wk h i).imp .drop fun ⟨j, hj⟩ => ⟨j, congrArg Idx.there hj⟩

/-- What the second of two thinnings drops, both do. -/
theorem trans {Ε : Ctx} (h : Thin Γ Δ) {k : Thin Δ Ε} {i : Idx Ε t} (hi : k.Drops i) :
    (h.trans k).Drops i := fun j hj => hi (j.wk h) ((Idx.wk_trans h k j).symm.trans hj)

/-- What the first of two thinnings drops, both do. -/
theorem trans_wk {Ε : Ctx} {h : Thin Γ Δ} {i : Idx Δ t} (hi : h.Drops i) (k : Thin Δ Ε) :
    (h.trans k).Drops (i.wk k) := fun j hj =>
  hi j (Idx.wk_inj k ((Idx.wk_trans h k j).symm.trans hj))

end Thin.Drops

/-! ## A local, set -/

/-- An assignment of a value that evaluates sets the local, and nothing else. -/
theorem TRun.assignLocal_ok {p : PrimTy} (i : Idx Γ (.val p)) {r : Val C Γ p} {σ : State C Γ}
    {v : p.Denote} (hv : r.evalT σ = .ok v) :
    TRun.assignLocal i r σ = .ok ⟨σ.setLocal i v, List.prefix_refl _⟩ := by
  simp only [TRun.assignLocal, hv]
  rfl

/-! ## A dropped local, over a weakened run -/

/-- A dropped local is read from what the dropped positions hold. -/
theorem TEnv.get_congr_off {H : HTy} {t : LTy} : {Γ Δ : Ctx} → {h : Thin Γ Δ} → {i : Idx Δ t} →
    h.Drops i → {d d' : TEnv C H Δ} → TEnv.off h d = TEnv.off h d' → TEnv.get i d = TEnv.get i d'
  | _, _, .refl, i, hi, _, _, _ => absurd (Idx.wk_refl i) (hi i)
  | _, _, .keep _, .here, hi, _, _, _ => absurd rfl (hi .here)
  | _, _, .keep h, .there i, hi, _, _, hd =>
    get_congr_off (h := h) (i := i) (fun j hj => hi j.there (congrArg _ hj)) hd
  | _, _, .drop _, .here, _, _, _, hd => eq_of_heq (Sigma.mk.inj (List.cons.inj hd).1).2
  | _, _, .drop h, .there i, hi, _, _, hd =>
    get_congr_off (h := h) (i := i) (fun j hj => hi j (congrArg _ hj)) (List.cons.inj hd).2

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
  TWkRel.get_dropped (Stmt.wk_over h s) hi (hr ▸
    show TWkRel _ _ (s.run (σ.thin h)) ((s.wk h).2.2.run σ) from (Stmt.run_thin s h).rel σ)

/-- **A weakened sequence leaves every dropped local at its value.** -/
theorem Prog.run_dropped {Γ' : Ctx} (P : Prog C Γ Γ') {h : Thin Γ Δ} {t : LTy} {i : Idx Δ t}
    (hi : h.Drops i) {σ : State C Δ} {b : Out C σ.H (P.wk h).1}
    (hr : (P.wk h).2.2.run σ = .ok b) :
    TEnv.get (i.ext (P.wk h).2.2.ext) b.st.env = LTy.TDenote.wk b.ext t (TEnv.get i σ.env) :=
  TWkRel.get_dropped (Prog.wk_over P h) hi (hr ▸
    show TWkRel _ _ (P.run (σ.thin h)) ((P.wk h).2.2.run σ) from (Prog.run_thin P h).rel σ)

/-- At a primitive type the weakening is the identity: a Boolean flag on top
of the context, set and then left behind by a weakened program. -/
example (P : Prog C Γ Γ) (σ : State C (.val .bool :: Γ)) (v : Bool)
    {b : Out C σ.H (P.wk (.drop (t := .val .bool) .refl)).1}
    (hr : (P.wk (.drop .refl)).2.2.run (σ.setLocal .here v) = .ok b) :
    TEnv.get (Idx.here.ext (P.wk (.drop .refl)).2.2.ext) b.st.env = v :=
  Prog.run_dropped P (.here _) hr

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

/-- info: 'Solidity.State.thin_lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.State.thin_lift
/-- info: 'Solidity.TRun.Thins.rel' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.TRun.Thins.rel
/-- info: 'Solidity.Idx.wk_inj' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Idx.wk_inj
/-- info: 'Solidity.Thin.Drops.wk_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Thin.Drops.wk_ne
/-- info: 'Solidity.Thin.Drops.or_wk' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Thin.Drops.or_wk
/-- info: 'Solidity.Thin.Drops.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Thin.Drops.trans
/-- info: 'Solidity.Thin.Drops.trans_wk' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Thin.Drops.trans_wk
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
