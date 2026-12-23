import Solidity.Calculus.LabelledOld.Simulation

/-!
# The rules of labelled programs are sound

`Derives.sound`: where the formula the rules leave holds, the run comes to
no claim that fails, does not panic, and ends where the postcondition holds.
-/

namespace Solidity.LabelledOld

variable {C : Contract}

/-! ## Ends, panics and conditions of a simulated run -/

/-- A label not found is not in scope. -/
theorem Scope.at?_none {Δ : Ctx} {Λ : Scope Δ} {L : Label} (h : Λ.at? L = none) : ∀ x ∈ Λ, x.1 ≠ L := by
  intro x hx
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) x hx
  simpa only [decide_eq_true_eq] using this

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

/-! ## Soundness -/

/-- What a derivation says of the run from `s`: the claims it comes to hold,
it does not panic, it leaves the captures in scope, and it ends in a ghost
state where what follows holds. -/
structure Good {Γ Γ' Δ : Ctx} (θ : Thin Γ Δ) (Λ : Scope Δ) (P : Labelled C Γ Γ') (post : Post C Γ' Δ)
    (s : Config C Γ) : Prop where
  arrives : ∀ {Γ₁ : Ctx} (B : Claim C Γ₁) (t : Config C Γ₁), Arrives P s B t → B.Holds t
  noPanic : P.run s ≠ .error .panic
  keeps : ∀ t, P.run s = .ok t → ∀ x ∈ Λ, t.2 x.1 = s.2 x.1
  ends : ∀ t, P.run s = .ok t → ∃ (Δ' : Ctx) (e : Ext Δ Δ') (θ' : Thin Γ' Δ') (Λ' : Scope Δ')
    (ψ : Fml C Δ') (τ' : State C Δ'), post e θ' Λ' ψ ∧ Sim θ' Λ' t τ' ∧ holds τ' ψ ∧
      EndsAs C P.ext θ e θ' ∧ ∀ x ∈ Λ.ext e, x ∈ Λ'

/-- A scope past two runs of locals, one after the other. -/
theorem Scope.ext_trans {Δ Δ₁ Δ₂ : Ctx} (Λ : Scope Δ) (e : Ext Δ Δ₁) (e' : Ext Δ₁ Δ₂) :
    Λ.ext (e.trans e') = (Λ.ext e).ext e' := by
  have hi : ∀ {t : LTy} (i : Idx Δ t), i.ext (e.trans e') = (i.ext e).ext e' := fun i =>
    Idx.toNat_inj _ _ (by
      have h₁ := (e.trans e').length_eq
      have h₂ := e.length_eq
      have h₃ := e'.length_eq
      rw [Ext.toNat_idx, Ext.toNat_idx, Ext.toNat_idx]
      omega)
  simp only [Scope.ext, List.map_map, Function.comp_def, At.ext, hi]

/-- A loop's arrivals, by an invariant `K` of its heads. -/
theorem Arrives.loop {Γ Γ' Γ₁ : Ctx} {P : Labelled C Γ Γ'} {s : Config C Γ} {B : Claim C Γ₁}
    {t : Config C Γ₁} (h : Arrives P s B t) : ∀ {Γ₂ : Ctx} {I : Claim C Γ} {c : Val C Γ .bool}
      {body : Labelled C Γ Γ₂} {Q : Labelled C Γ Γ'}, P = .loop I c body Q →
      ∀ K : Config C Γ → Prop, K s →
      (∀ u, K u → I.Holds u ∧
        (c.evalT u.1 = .ok true →
          (∀ {Γ₃ : Ctx} (B : Claim C Γ₃) t, Arrives body u B t → B.Holds t) ∧
          ∀ v, body.run u = .ok v → K (Labelled.dropC body.ext v)) ∧
        (c.evalT u.1 = .ok false →
          ∀ {Γ₃ : Ctx} (B : Claim C Γ₃) t, Arrives Q u B t → B.Holds t)) → B.Holds t := by
  induction h with
  | here | assert | code | label | thn | els | join => intro _ _ _ _ _ e; cases e
  | head => intro _ _ _ _ _ e K hK hs; cases e; exact (hs _ hK).1
  | body hc h => intro _ _ _ _ _ e K hK hs; cases e; exact ((hs _ hK).2.1 hc).1 _ _ h
  | turn hc hr _ ih =>
    intro _ _ _ _ _ e K hK hs
    cases e
    exact ih rfl K (((hs _ hK).2.1 hc).2 _ hr) hs
  | done hc h => intro _ _ _ _ _ e K hK hs; cases e; exact (hs _ hK).2.2 hc _ _ h

/-- A modality of one program: what it says of the run. -/
theorem holds_code {Γ Γ₁ : Ctx} {P : Prog C Γ Γ₁} {φ : Fml C Γ₁} {σ : State C Γ}
    (h : holds σ (.modal .box P .nil φ)) : Modality.box.afterRunTR (holds · φ) (Prog.runSt σ P) := by
  have := (holds_modal_iff σ P .nil φ).1 h
  revert this
  cases Prog.runSt σ P <;> exact id

/-- **A scope, then the rest `Q`**: `R` is the branch taken, or no turn of a
loop, `W` the statement and what follows it. -/
theorem Good.scope {Γ Γ₁ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {R : Labelled C Γ Γ₁}
    {Q W : Labelled C Γ Γ'} {post : Post C Γ' Δ} {φ : Fml C Δ} {s : Config C Γ}
    (g : Good θ Λ R (Post.pop φ) s) (hoff : ∀ x ∈ Λ, x.2.Off C θ)
    (ih : ∀ (s : Config C Γ) (σ' : State C Δ), Sim θ Λ s σ' → holds σ' φ → Good θ Λ Q post s)
    (hrun : W.run s = ((R.run s).map (Labelled.dropC R.ext)).bind Q.run)
    (harr : ∀ {Γ₂ : Ctx} (B : Claim C Γ₂) t, Arrives W s B t → Arrives R s B t ∨
      ∃ u, R.run s = .ok u ∧ Arrives Q (Labelled.dropC R.ext u) B t) : Good θ Λ W post s := by
  have next : ∀ u, R.run s = .ok u → Good θ Λ Q post (Labelled.dropC R.ext u) := fun u hu => by
    obtain ⟨Δ', e, θ', Λ', ψ, τ', hp, h₁, h₂, h₃, h₄⟩ := g.ends _ hu
    cases hp
    exact ih _ _ (h₁.pop h₃ h₄ hoff) ((holds_upd_popNil .box e τ' φ).1 h₂)
  have hr : ∀ r, W.run s = r → (∃ e, R.run s = .error e ∧ r = .error e) ∨
      ∃ u, R.run s = .ok u ∧ Q.run (Labelled.dropC R.ext u) = r := fun r e => by
    rw [hrun] at e
    cases hR : R.run s with
    | error e' => rw [hR] at e; exact .inl ⟨e', rfl, e.symm⟩
    | ok u => rw [hR] at e; exact .inr ⟨u, rfl, e⟩
  refine ⟨fun B t h => ?_, fun h => ?_, fun t e x hx => ?_, fun t e => ?_⟩
  · rcases harr B t h with h | ⟨u, hu, h⟩
    · exact g.arrives B t h
    · exact (next u hu).arrives B t h
  · rcases hr _ h with ⟨e, he, h⟩ | ⟨u, hu, h⟩
    · cases h; exact g.noPanic he
    · exact (next u hu).noPanic h
  · rcases hr _ e with ⟨_, _, h⟩ | ⟨u, hu, h⟩
    · cases h
    · exact ((next u hu).keeps t h x hx).trans (g.keeps u hu x hx)
  · rcases hr _ e with ⟨_, _, h⟩ | ⟨u, hu, h⟩
    · cases h
    · obtain ⟨Δ', e', θ', Λ', ψ, τ', hp, h₁, h₂, h₃, h₄⟩ := (next u hu).ends t h
      exact ⟨Δ', e', θ', Λ', ψ, τ', hp, h₁, h₂, Ext.eq_of_depth Q.ext W.ext ▸ h₃, h₄⟩

/-- **`whileInvariantBox` is sound**: the invariant holds at every head, each
one a state of the loop's frame past the first. -/
theorem Good.loop {Γ Γ₁ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {I : Claim C Γ} {c : Val C Γ .bool}
    {body : Labelled C Γ Γ₁} {Q : Labelled C Γ Γ'} {post : Post C Γ' Δ} {ι φ φ₁ : Fml C Δ}
    {xs : List ((t : LTy) × Idx Δ t)} {hv : Option (List Name)} {s : Config C Γ} {σ' : State C Δ}
    (hI : Λ.resolve θ I = .ok ι) (hf : (body.erase.wk θ).2.2.frame = some (xs, hv))
    (ih : ∀ (s : Config C Γ) (σ' : State C Δ), Sim θ Λ s σ' → holds σ' φ → Good θ Λ Q post s)
    (ih₁ : ∀ (s : Config C Γ) (σ' : State C Δ), Sim θ Λ s σ' → holds σ' φ₁ →
      Good θ Λ body (Post.pop ι) s) (hs : Sim θ Λ s σ')
    (hφ : holds σ' (.and ι (Fml.anonHavoc xs hv (.imp ι (splitFml (c.wk θ) φ₁ φ))))) :
    Good θ Λ (.loop I c body Q) post s := by
  obtain ⟨hι, hA⟩ := hφ
  obtain ⟨μ, hwμ⟩ := Prog.frame_within hf
  have hxs := (Prog.frame_some hf).2
  -- a loop head: the ghost state agrees with `σ'` but where the body writes
  let K : Config C _ → Prop := fun u => (∀ x ∈ Λ, u.2 x.1 = s.2 x.1) ∧
    ∃ τ' : State C _, Sim θ Λ u τ' ∧ TGFrame μ σ' τ' ∧ FrameKeeps hv σ' τ' ∧
      TLocAgree 0 (Prog.writesAt 0 (body.erase.wk θ).2.2) σ'.env τ'.env ∧ holds τ' ι
  have hK0 : K s := ⟨fun _ _ => rfl, σ', hs, TGFrame.refl σ', FrameKeeps.refl _ σ', TLocAgree.refl _, hι⟩
  -- the body from a head where the condition holds, and the rest where it does not
  have hbody : ∀ u, K u → c.evalT u.1 = .ok true → Good θ Λ body (Post.pop ι) u := by
    rintro u ⟨_, τ', hsim, hg, hk, hag, hi⟩ hc
    exact ih₁ _ _ hsim ((holds_anonHavoc hxs hg hag hk hA hi).1 (hsim.cond c hc))
  have hrest : ∀ u, K u → c.evalT u.1 = .ok false → Good θ Λ Q post u := by
    rintro u ⟨_, τ', hsim, hg, hk, hag, hi⟩ hc
    exact ih _ _ hsim ((holds_anonHavoc hxs hg hag hk hA hi).2 (hsim.cond c hc))
  have hturn : ∀ u, K u → c.evalT u.1 = .ok true → ∀ v, body.run u = .ok v →
      K (Labelled.dropC body.ext v) := by
    intro u hKu hc v hv'
    have g := hbody u hKu hc
    obtain ⟨hh, τ', hsim, hg, hk, hag, hi⟩ := hKu
    -- the invariant, at the end of the body
    have hIv : I.Holds (Labelled.dropC body.ext v) := by
      obtain ⟨Δ', e, θ', Λ', ψ, τ₂, hp, h₁, h₂, h₃, h₄⟩ := g.ends _ hv'
      cases hp
      exact ((h₁.pop h₃ h₄ hs.off).resolve hI).1 ((holds_upd_popNil .box e τ₂ ι).1 h₂)
    -- the frame, from the erased body's run
    have her : Prog.runSt u.1 body.erase = .ok v.1 := by rw [← Labelled.run_erase, hv']; rfl
    obtain ⟨o, ho, hsim'⟩ := hsim.code body.erase her
    have hpop := hsim'.pop (Λ := Λ) (.of_over (Prog.wk_over body.erase θ)) (fun _ h => h) hs.off
    have hsim₁ : Sim θ Λ (Labelled.dropC body.ext v) (o.st.drop (body.erase.wk θ).2.2.ext) :=
      ⟨hpop.st, fun x hx => (g.keeps v hv' x hx).trans (hpop.read x hx), hs.off⟩
    obtain ⟨hg', ha'⟩ := Prog.run_frame _ hwμ 0 ho
    exact ⟨fun x hx => (g.keeps v hv' x hx).trans (hh x hx), _, hsim₁, hg.trans (hg'.withEnv _),
      hk.trans (Prog.frame_keeps hf ho), hag.trans ha', (hsim₁.resolve hI).2 hIv⟩
  have hloop : (∀ u, TLoop.run (fun s => (body.run s).map (Labelled.dropC body.ext))
        (fun s => c.evalT s.1) s = .ok u → K u ∧ c.evalT u.1 = .ok false) ∧
      TLoop.run (fun s => (body.run s).map (Labelled.dropC body.ext)) (fun s => c.evalT s.1) s ≠
        .error .panic := by
    refine TLoop.run_induct (P := K)
      (Q := fun r => (∀ u, r = .ok u → K u ∧ c.evalT u.1 = .ok false) ∧ r ≠ .error .panic)
      hK0 (fun u hu => ?_) ⟨fun _ h => (by cases h), fun h => (by cases h)⟩
    unfold TLoop.step
    dsimp only
    cases hc : c.evalT u.1 with
    | error e => exact ⟨fun _ h => (by cases h), fun h => (by cases h; exact Val.evalT_noPanic u.1 c hc)⟩
    | ok b =>
      cases b with
      | false => exact ⟨fun _ h => (by cases h; exact ⟨hu, hc⟩), fun h => (by cases h)⟩
      | true =>
        have g := hbody u hu hc
        have ht := hturn u hu hc
        revert g ht
        cases hb : body.run u with
        | error e => exact fun g _ => ⟨fun _ h => (by cases h), fun h => (by cases h; exact g.noPanic hb)⟩
        | ok v => exact fun _ ht => ht v rfl
  have hr : ∀ r, (Labelled.loop I c body Q).run s = r →
      (∃ e, e ≠ .panic ∧ r = .error e) ∨ ∃ u, K u ∧ c.evalT u.1 = .ok false ∧ Q.run u = r := by
    intro r e
    change Except.bind (TLoop.run _ _ s) _ = r at e
    cases hl : TLoop.run (fun s => (body.run s).map (Labelled.dropC body.ext))
        (fun s => c.evalT s.1) s with
    | error e' => rw [hl] at e; exact .inl ⟨e', fun h => hloop.2 (h ▸ hl), e.symm⟩
    | ok u => rw [hl] at e; exact .inr ⟨u, (hloop.1 u hl).1, (hloop.1 u hl).2, e⟩
  refine ⟨fun B t h => ?_, fun h => ?_, fun t e x hx => ?_, fun t e => ?_⟩
  · refine h.loop rfl K hK0 fun u hu => ⟨?_, fun hc => ⟨(hbody u hu hc).arrives, hturn u hu hc⟩,
      fun hc => (hrest u hu hc).arrives⟩
    obtain ⟨_, _, hsim, _, _, _, hi⟩ := hu
    exact (hsim.resolve hI).1 hi
  · rcases hr _ h with ⟨e, he, h⟩ | ⟨u, hu, hc, h⟩
    · cases h; exact he rfl
    · exact (hrest u hu hc).noPanic h
  · rcases hr _ e with ⟨_, _, h⟩ | ⟨u, hu, hc, h⟩
    · cases h
    · exact ((hrest u hu hc).keeps t h x hx).trans (hu.1 x hx)
  · rcases hr _ e with ⟨_, _, h⟩ | ⟨u, hu, hc, h⟩
    · cases h
    · obtain ⟨Δ', e', θ', Λ', ψ, τ', hp, h₁, h₂, h₃, h₄⟩ := (hrest u hu hc).ends t h
      exact ⟨Δ', e', θ', Λ', ψ, τ', hp, h₁, h₂,
        Ext.eq_of_depth Q.ext (Labelled.loop I c body Q).ext ▸ h₃, h₄⟩

/-- **The rules are sound.** -/
theorem Derives.sound {Γ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : Scope Δ} {P : Labelled C Γ Γ'}
    {post : Post C Γ' Δ} {φ : Fml C Δ} (h : Derives θ Λ P @post φ) :
    ∀ (s : Config C Γ) (σ' : State C Δ), Sim θ Λ s σ' → holds σ' φ → Good θ Λ P post s := by
  induction h with
  | @emptyModality _ _ θ Λ _ φ h =>
    intro s σ' hs hφ
    exact ⟨fun _ _ h => (by cases h), fun h => Except.noConfusion (h : Except.ok s = _),
        fun t e x _ => (by cases e; rfl), fun t e => by
      cases e
      refine ⟨_, .refl, θ, Λ, φ, σ', h, hs, hφ, fun _ _ => rfl, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hy⟩
  | @labelCode _ _ _ _ θ Λ P Q _ _ _ ih =>
    intro s σ' hs hφ
    have hP := holds_code hφ
    cases hr : Prog.runSt s.1 P with
    | error e =>
      rw [hs.panic P hr] at hP
      have hrun : (Labelled.code P Q).run s = .error e := by
        show Except.bind _ _ = _
        rw [hr]; rfl
      refine ⟨fun B t h => ?_, fun he => (by rw [hrun] at he; cases he; exact hP.2 rfl), fun t e => (by rw [hrun] at e; cases e),
        fun t e => (by rw [hrun] at e; cases e)⟩
      cases h with
      | code hr' _ => rw [hr] at hr'; cases hr'
    | ok τ =>
      obtain ⟨o, ho, hsim⟩ := hs.code P hr
      have hrs : Prog.runSt σ' (P.wk θ).2.2 = .ok o.st := by unfold Prog.runSt; rw [ho]; rfl
      rw [hrs] at hP
      have g := ih _ _ hsim hP.1
      have hrun : (Labelled.code P Q).run s = Q.run (τ, s.2) := by
        show Except.bind _ _ = _
        rw [hr]; rfl
      refine ⟨fun B t h => ?_, hrun ▸ g.noPanic, fun t e x hx => ?_, fun t e => ?_⟩
      · cases h with
        | code hr' h => rw [hr] at hr'; cases hr'; exact g.arrives _ _ h
      · exact g.keeps t (hrun ▸ e) _ (List.mem_map_of_mem hx)
      · obtain ⟨Δ', e', θ', Λ', ψ, τ', hp, h₁, h₂, h₃, h₄⟩ := g.ends t (hrun ▸ e)
        exact ⟨Δ', _, θ', Λ', ψ, τ', hp, h₁, h₂, (EndsAs.of_over (Prog.wk_over P θ)).trans h₃,
          fun x hx => h₄ x (Scope.ext_trans Λ _ _ ▸ hx)⟩
  | @labelCapture _ _ _ θ Λ L Q _ _ hL _ ih =>
    intro s σ' hs hφ
    have hne := Scope.at?_none hL
    have g := ih _ _ (hs.capture (.named L) hne) ((holds_snapAt _ _ _).1 hφ)
    refine ⟨fun B t h => ?_, g.noPanic, fun t e x hx => ?_, fun t e => ?_⟩
    · cases h with
      | label h => exact g.arrives _ _ h
    · rw [g.keeps t e _ (.tail _ (List.mem_map_of_mem hx))]
      simp only [History.capture, hne x hx, if_false]
    · obtain ⟨Δ', e', θ', Λ', ψ, τ', hp, h₁, h₂, h₃, h₄⟩ := g.ends t e
      exact ⟨Δ', _, θ', Λ', ψ, τ', hp, h₁, h₂,
        EndsAs.trans (e₁ := .refl) (θ₁ := θ.drop.drop) (fun _ _ => rfl) h₃,
        fun x hx => h₄ x (by
          rw [Scope.ext_trans] at hx
          exact List.mem_cons_of_mem _ hx)⟩
  | @labelAssert _ _ _ θ Λ A Q _ α φ hA _ ih =>
    intro s σ' hs hφ
    have g := ih _ _ hs (hφ.2 hφ.1)
    refine ⟨fun B t h => ?_, g.noPanic, g.keeps, g.ends⟩
    cases h with
    | here => exact (hs.resolve hA).1 hφ.1
    | assert h => exact g.arrives _ _ h
  | @ifElseSplit _ _ _ _ _ θ Λ c thn els Q _ φ _ _ _ _ _ ih ih₁ ih₂ =>
    intro s σ' hs hφ
    cases hc : c.evalT s.1 with
    | error e =>
      have hrun : ∀ {Γ₃ : Ctx} (X : Labelled C _ Γ₃), (Labelled.ite c thn els X).run s = .error e :=
        fun X => by
          show Except.bind (Except.bind _ _) _ = _
          rw [hc]; rfl
      refine ⟨fun B t h => ?_, fun h => ?_, fun t h => ?_, fun t h => ?_⟩
      · cases h with
        | thn hc' _ | els hc' _ => rw [hc] at hc'; cases hc'
        | join hr _ => rw [hrun] at hr; cases hr
      · rw [hrun] at h; cases h; exact Val.evalT_noPanic s.1 c hc
      all_goals rw [hrun] at h; cases h
    | ok v =>
      have hb := hs.cond c hc
      cases v with
      | true =>
        have hrun : ∀ {Γ₃ : Ctx} (X : Labelled C _ Γ₃), (Labelled.ite c thn els X).run s =
            ((thn.run s).map (Labelled.dropC thn.ext)).bind X.run := fun X => by
          show Except.bind (Except.bind _ _) _ = _
          rw [hc]; rfl
        refine (ih₁ _ _ hs (hφ.1 hb)).scope hs.off ih (hrun Q) fun B t h => ?_
        cases h with
        | thn _ h => exact .inl h
        | els hc' _ => rw [hc] at hc'; cases hc'
        | join hr h =>
          rw [hrun] at hr
          cases ht : thn.run s with
          | error => rw [ht] at hr; cases hr
          | ok u => rw [ht] at hr; cases hr; exact .inr ⟨u, rfl, h⟩
      | false =>
        have hrun : ∀ {Γ₃ : Ctx} (X : Labelled C _ Γ₃), (Labelled.ite c thn els X).run s =
            ((els.run s).map (Labelled.dropC els.ext)).bind X.run := fun X => by
          show Except.bind (Except.bind _ _) _ = _
          rw [hc]; rfl
        refine (ih₂ _ _ hs (hφ.2 hb)).scope hs.off ih (hrun Q) fun B t h => ?_
        cases h with
        | thn hc' _ => rw [hc] at hc'; cases hc'
        | els _ h => exact .inl h
        | join hr h =>
          rw [hrun] at hr
          cases ht : els.run s with
          | error => rw [ht] at hr; cases hr
          | ok u => rw [ht] at hr; cases hr; exact .inr ⟨u, rfl, h⟩
  | whileInvariantBox hI hf _ _ ih ih₁ => exact fun _ _ hs hφ => Good.loop hI hf ih ih₁ hs hφ

/-- **A labelled program with a valid obligation does what its claims say.** -/
theorem Labelled.correct_of_obligation {Γ Γ' : Ctx} {req : Fml C Γ} {P : Labelled C Γ Γ'}
    {ens : Claim C Γ'} {φ : Fml C Γ} (h : P.obligation req ens = .ok φ)
    (hφ : ∀ σ : State C Γ, holds σ φ) : Correct req P ens := by
  intro σ hreq
  unfold Labelled.obligation at h
  split at h
  · cases h
  · next ψ hψ =>
    cases h
    have h0 : Sim (C := C) .refl [] (σ, fun _ => none) σ := ⟨rfl, nofun, nofun⟩
    have g := (P.vc_derives _ _ _ hψ).sound _ _ (h0.capture .entry nofun)
      ((holds_snapAt _ _ _).1 (hφ σ hreq))
    refine ⟨g.arrives, ?_, g.noPanic⟩
    cases hr : P.run (σ, History.entry σ) with
    | error => trivial
    | ok t =>
      obtain ⟨_, _, _, _, _, _, hp, h₁, h₂, _, _⟩ := g.ends t hr
      exact (h₁.resolve hp).1 h₂

end Solidity.LabelledOld
