import Solidity.Calculus.LabelledOld.Rules

/-!
# The ghost state of a labelled program

The ghost state `σ'` over `Δ` simulates the configuration `s` over `Γ`
(`Sim`): its locals are `s`'s, and each label in scope holds what the history
last captured there.  A run keeps the snapshots since no statement writes a
local its own context does not have (`Prog.run_wk`).  `Sim.resolve` is the
lookup law and `holds_snapAt` the capture law.
-/

namespace Solidity.LabelledOld

open Solidity.Decide (Ren)

variable {C : Contract}

/-! ## Positions of the snapshots -/

/-- The position is none of `Γ`'s: what `θ` keeps does not change it. -/
def OffAt (C : Contract) {Γ Δ : Ctx} {t : LTy} (θ : Thin Γ Δ) (i : Idx Δ t) : Prop :=
  ∀ (H : HTy) (x : TEnv C H Γ) (d : TEnv C H Δ), TEnv.get i (TEnv.put θ x d) = TEnv.get i d

/-- Both of a label's positions are the ghost context's. -/
def At.Off (C : Contract) {Γ Δ : Ctx} (θ : Thin Γ Δ) (a : At Δ) : Prop :=
  OffAt C θ a.store ∧ OffAt C θ a.ledger

/-- Such a position stays one past a program's locals. -/
theorem OffAt.over {Γ Γ' Δ Δ' : Ctx} {t : LTy} {e : Ext Γ Γ'} {θ : Thin Γ Δ} {e' : Ext Δ Δ'}
    {θ' : Thin Γ' Δ'} (ho : Thin.Over e θ e' θ') {i : Idx Δ t} (h : OffAt C θ i) :
    OffAt C θ' (i.ext e') := fun H x d => by
  rw [TEnv.get_ext_drop i e', TEnv.get_ext_drop i e', (ho.tenv x d).1, h]

/-- Such a position stays one under one more ghost local. -/
theorem OffAt.drop {Γ Δ : Ctx} {t u : LTy} {θ : Thin Γ Δ} {i : Idx Δ t} (h : OffAt C θ i) :
    OffAt C (θ.drop (t := u)) (.there i) := fun H x d => h H x d.2

/-- Two backgrounds that agree on what `θ` drops agree at such a position. -/
theorem OffAt.congr {Γ Δ : Ctx} {t : LTy} {θ : Thin Γ Δ} {i : Idx Δ t} (h : OffAt C θ i) {H : HTy}
    {d d' : TEnv C H Δ} (hd : TEnv.off θ d = TEnv.off θ d') : TEnv.get i d = TEnv.get i d' := by
  rw [← h H (TEnv.thin θ d) d, ← h H (TEnv.thin θ d) d', TEnv.put_congr θ _ hd]

/-- **`e'` pops on `Δ` what `e` pops on `Γ`**, and the labels of the scope: the
locals of `Γ` are the same either way. -/
def EndsAs (C : Contract) {Γ Γ' Δ Δ' : Ctx} (e : Ext Γ Γ') (θ : Thin Γ Δ) (e' : Ext Δ Δ')
    (θ' : Thin Γ' Δ') : Prop :=
  ∀ (H : HTy) (d : TEnv C H Δ'), TEnv.thin θ (TEnv.drop e' d) = TEnv.drop e (TEnv.thin θ' d)

/-- A weakened program's end pops what the program's does. -/
theorem EndsAs.of_over {Γ Γ' Δ Δ' : Ctx} {e : Ext Γ Γ'} {θ : Thin Γ Δ}
    {e' : Ext Δ Δ'} {θ' : Thin Γ' Δ'} (ho : Thin.Over e θ e' θ') : EndsAs C e θ e' θ' := by
  intro H d
  induction ho with
  | refl => rfl
  | push _ ih => exact ih d.2

/-- Two ends in a row. -/
theorem EndsAs.trans {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ : Ctx} {e₁ : Ext Γ Γ₁} {e₂ : Ext Γ₁ Γ₂} {e : Ext Γ Γ₂}
    {θ : Thin Γ Δ} {θ₁ : Thin Γ₁ Δ₁} {θ₂ : Thin Γ₂ Δ₂} {e₁' : Ext Δ Δ₁} {e₂' : Ext Δ₁ Δ₂}
    (h₁ : EndsAs C e₁ θ e₁' θ₁) (h₂ : EndsAs C e₂ θ₁ e₂' θ₂) :
    EndsAs C e θ (e₁'.trans e₂') θ₂ := fun H d => by
  rw [Ext.eq_of_depth e (e₁.trans e₂), TEnv.drop_trans, TEnv.drop_trans, h₁, h₂]

/-! ## Simulation -/

/-- **The ghost state `σ'` simulates `s`**: the program's locals and the rest
of the state are `s`'s, and each label in scope holds its last capture. -/
structure Sim {Γ Δ : Ctx} (θ : Thin Γ Δ) (Λ : Scope Δ) (s : Config C Γ) (σ' : State C Δ) : Prop where
  st : σ'.thin θ = s.1
  read : ∀ x ∈ Λ, s.2 x.1 = some (x.2.read σ')
  off : ∀ x ∈ Λ, x.2.Off C θ

/-- A label's snapshots, read past more locals, are the ones below them. -/
theorem At.read_ext {Δ Δ' : Ctx} (a : At Δ) (e : Ext Δ Δ') (σ : State C Δ') :
    (a.ext e).read σ = a.read (σ.drop e) := by
  simp only [At.read, At.ext, State.drop, TEnv.get_ext_drop]

/-- A scope's end: what it holds of the labels in scope outside, it still does. -/
theorem Sim.pop {Γ Γ' Δ Δ' : Ctx} {e : Ext Γ Γ'} {θ : Thin Γ Δ} {e' : Ext Δ Δ'} {θ' : Thin Γ' Δ'}
    {Λ : Scope Δ} {Λ' : Scope Δ'} {t : Config C Γ'} {τ' : State C Δ'} (h : Sim θ' Λ' t τ')
    (ho : EndsAs C e θ e' θ') (hΛ : ∀ x ∈ Λ.ext e', x ∈ Λ') (hoff : ∀ x ∈ Λ, x.2.Off C θ) :
    Sim θ Λ (Labelled.dropC e t) (τ'.drop e') where
  st := by
    show State.thin θ (τ'.drop e') = t.1.drop e
    rw [← h.st]
    simp only [State.thin, State.drop, State.withEnv, ho _ _]
  read x hx := by
    show t.2 x.1 = _
    rw [h.read _ (hΛ _ (List.mem_map_of_mem hx)), At.read_ext]
  off := hoff

/-- **A capture**: the ghost state with the snapshot declared. -/
theorem Sim.capture {Γ Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {s : Config C Γ} {σ' : State C Δ}
    (h : Sim θ Λ s σ') (L : Label) (hL : ∀ x ∈ Λ, x.1 ≠ L) :
    Sim θ.drop.drop (Λ.capture L) (s.1, s.2.capture L s.1) σ'.snap where
  st := h.st
  read x hx := by
    have hs : s.1.storage = σ'.storage ∧ s.1.net = σ'.net := by rw [← h.st]; exact ⟨rfl, rfl⟩
    cases hx with
    | head => simp only [History.capture, if_true, hs]; rfl
    | tail _ hx =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      simp only [History.capture, hL y hy, if_false, h.read y hy, At.read_ext]
      rfl
  off x hx := by
    cases hx with
    | head => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    | tail _ hx =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨((h.off y hy).1.drop).drop, ((h.off y hy).2.drop).drop⟩

/-- `Prog.run_wk` from a ghost state. -/
theorem run_wk_thin {Γ Γ₁ Δ : Ctx} (P : Prog C Γ Γ₁) (θ : Thin Γ Δ) (σ' : State C Δ) :
    TWkRel (H := σ'.H) (P.wk θ).2.1 (TEnv.off θ σ'.env) (Prog.run (σ'.thin θ) P)
      (Prog.run σ' (P.wk θ).2.2) := by
  have hw : TWkRel (H := σ'.H) (P.wk θ).2.1 (TEnv.off θ σ'.env) (Prog.run (σ'.thin θ) P)
      (Prog.run (σ'.withEnv (TEnv.put θ (TEnv.thin θ σ'.env) σ'.env)) (P.wk θ).2.2) :=
    Prog.run_wk P θ (σ'.thin θ) σ'.env
  rw [TEnv.put_thin] at hw
  exact hw

/-- **A program weakened runs as it did, and keeps every snapshot.** -/
theorem Sim.code {Γ Γ₁ Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {s : Config C Γ} {σ' : State C Δ}
    (h : Sim θ Λ s σ') (P : Prog C Γ Γ₁) {τ : State C Γ₁} (hr : Prog.runSt s.1 P = .ok τ) :
    ∃ o, Prog.run σ' (P.wk θ).2.2 = .ok o ∧
      Sim (P.wk θ).2.1 (Λ.ext (P.wk θ).2.2.ext) (τ, s.2) o.st := by
  obtain ⟨_, h'⟩ := s
  obtain rfl := h.st
  have hw := run_wk_thin P θ σ'
  unfold Prog.runSt at hr
  cases ha : Prog.run (σ'.thin θ) P with
  | error => rw [ha] at hr; cases hr
  | ok a =>
    rw [ha] at hr hw
    cases hr
    cases hb : Prog.run σ' (P.wk θ).2.2 with
    | error => rw [hb] at hw; exact hw.elim
    | ok b =>
      rw [hb] at hw
      obtain ⟨d, hd, rfl⟩ := hw
      have ho := Prog.wk_over P θ
      refine ⟨_, rfl, ?_, fun x hx => ?_, fun x hx => ?_⟩
      · show State.withEnv _ (TEnv.thin _ (TEnv.put _ a.st.env d)) = a.st
        rw [TEnv.thin_put]; rfl
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨hs, hl⟩ := h.off y hy
        have hoff : TEnv.off θ (TEnv.drop (P.wk θ).2.2.ext d) = TEnv.off θ (TEnv.wk a.ext Δ σ'.env) := by
          rw [(ho.tenv a.st.env d).2, hd, TEnv.off_wk]
        have key : ∀ {t : LTy} (i : Idx Δ t), OffAt C θ i →
            TEnv.get (i.ext (P.wk θ).2.2.ext) (TEnv.put (P.wk θ).2.1 a.st.env d) =
              LTy.TDenote.wk a.ext t (TEnv.get i σ'.env) := fun i hi => by
          rw [TEnv.get_ext_drop, (ho.tenv a.st.env d).1, hi, hi.congr hoff, TEnv.get_wk]
        exact (h.read y hy).trans
          (congrArg some (Prod.ext (key _ hs).symm (key _ hl).symm))
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨(h.off y hy).1.over ho, (h.off y hy).2.over ho⟩

/-- A weakened program panics only where the program does. -/
theorem Sim.panic {Γ Γ₁ Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {s : Config C Γ} {σ' : State C Δ}
    (h : Sim θ Λ s σ') (P : Prog C Γ Γ₁) {e : THalt} (hr : Prog.runSt s.1 P = .error e) :
    Prog.runSt σ' (P.wk θ).2.2 = .error e := by
  have hw := run_wk_thin P θ σ'
  rw [← h.st] at hr
  unfold Prog.runSt at hr ⊢
  cases ha : Prog.run (σ'.thin θ) P with
  | ok => rw [ha] at hr; cases hr
  | error e' =>
    rw [ha] at hr hw
    cases hr
    cases hb : Prog.run σ' (P.wk θ).2.2 with
    | ok => rw [hb] at hw; exact hw.elim
    | error => rw [hb] at hw; cases hw; rfl

/-- A condition weakened evaluates as it did, and its term reads the value. -/
theorem Sim.cond {Γ Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {s : Config C Γ} {σ' : State C Δ}
    (h : Sim θ Λ s σ') (c : Val C Γ .bool) {b : Bool} (hc : c.evalT s.1 = .ok b) :
    holds σ' (.isBool (c.wk θ).lower b) := by
  rw [← h.st] at hc
  have hb := holds_isBool_lower c _ hc
  show (c.wk θ).lower.denote σ' = _
  rw [Val.lower_wk, Tm.denote_wk]
  exact hb

/-! ## Claims, looked up -/

/-- A label found is in scope. -/
theorem Scope.at?_mem {Δ : Ctx} {Λ : Scope Δ} {L : Label} {a : At Δ} (h : Λ.at? L = some a) :
    (L, a) ∈ Λ := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hx
  simp only [decide_eq_true_eq] at this
  subst this
  exact List.mem_of_find?_eq_some hx

/-- A label not found is not in scope. -/
theorem Scope.at?_none {Δ : Ctx} {Λ : Scope Δ} {L : Label} (h : Λ.at? L = none) : ∀ x ∈ Λ, x.1 ≠ L := by
  intro x hx
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) x hx
  simpa only [decide_eq_true_eq] using this

/-- Reading through a weakening is thinning the environment. -/
theorem TEnv.pull_wk_thin {H : HTy} {Γ Δ : Ctx} (θ : Thin Γ Δ) (d : TEnv C H Δ) :
    Solidity.Decide.TEnv.pull (Γ := Γ) ⟨fun i => i.wk θ⟩ d = TEnv.thin θ d :=
  TEnv.ext fun t i => by rw [Solidity.Decide.TEnv.get_pull, TEnv.get_thin_wk]

/-- What a resolved claim reads is what the history recalls. -/
theorem Sim.recall {Γ Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {s : Config C Γ} {σ' : State C Δ}
    (h : Sim θ Λ s σ') : (Ls : List Label) → {r : Ren (Snaps Ls Γ) Δ} → Λ.ren θ Ls = .ok r →
    recall s.2 s.1 Ls = some (σ'.pull r)
  | [], r, hr => by
    cases hr
    show some s.1 = _
    rw [← h.st]
    simp only [State.thin, State.pull, TEnv.pull_wk_thin]
  | L :: Ls, r, hr => by
    unfold Scope.ren at hr
    split at hr
    · cases hr
    · cases hr
    · next a r' ha hr' =>
      cases hr
      have hh := h.read _ (Scope.at?_mem ha)
      dsimp only at hh
      simp only [LabelledOld.recall, hh, h.recall Ls hr', Option.bind_some, Option.map_some]
      rfl

/-- **The lookup law**: a claim resolved by the scope holds of the ghost
state where the claim holds of the state and its history. -/
theorem Sim.resolve {Γ Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {s : Config C Γ} {σ' : State C Δ}
    (h : Sim θ Λ s σ') {A : Claim C Γ} {φ : Fml C Δ} (hA : Λ.resolve θ A = .ok φ) :
    holds σ' φ ↔ A.Holds s := by
  unfold Scope.resolve at hA
  split at hA
  · cases hA
  · next r hr =>
    split at hA
    · cases hA
    · next ψ hψ =>
      cases hA
      rw [Fml.holds_ren A.body r hψ, Claim.Holds, h.recall _ hr]
      exact ⟨fun hx => ⟨_, rfl, hx⟩, fun ⟨_, e, hx⟩ => Option.some.inj e ▸ hx⟩

/-- **The capture law**: past `{old@L := storage ‖ oldNet@L := net}` a formula
reads the state with the storage and the ledger it has there declared, the
state today's `snapOld` leaves (`State.snap`). -/
theorem holds_snapAt {Δ : Ctx} (L : Label) (X : Fml C (Olds ++ Δ)) (σ : State C Δ) :
    holds σ (.upd .box (snapAt L) X) ↔ holds σ.snap X := by
  have hl : (snapAt L : Upd C Δ _).Lands σ σ.globG σ.snap := ⟨rfl, rfl, fun i => by
    cases i with
    | here => rfl
    | there i => cases i with
      | here => rfl
      | there j => rfl⟩
  refine ⟨fun h => Upd.afterT.of_lands h hl, fun h => Upd.afterT_intro (fun he => ?_)
    fun _ σ' hL => (Upd.Lands.eq hl hL) ▸ h⟩
  have := hl.1
  rw [he] at this
  cases this

end Solidity.LabelledOld
