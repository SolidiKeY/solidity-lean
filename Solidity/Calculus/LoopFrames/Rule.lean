import Solidity.Calculus.LoopFrames.Run
import Solidity.Calculus.SoundLoops

/-!
# The invariant rule with a frame of locations

`whileInvariantBox` and `whileInvariantDiamond` (`Calculus/Blocks.lean`,
`loopStep`) with a finer anonymisation: where theirs replaces every state
variable the body writes, `{anon(F; xs)}` replaces only the locations of `F`,
and the locals `xs`:

`/// invariant I`
`while (i < n) { bank.balances[i] = 0; i++; }`

is proved with `{anon(bank.balances[*]; i)}`, so `bank.total` keeps its value.

The turn after the anonymisation is the root rule's, word for word
(`loopStep_box`, `loopStep_diamond`).  `F` must cover what the body writes,
aliases followed (`Prog.admits`).
-/

namespace Solidity.LoopFrames

variable {C : Contract} {Γ Γ₁ : Ctx}

/-! ## The anonymising modality -/

/-- The locals outside `xs` hold in `e'` what they hold in `e`. -/
def Outside {H H' : HTy} (xs : List ((t : LTy) × Idx Γ t)) (e : TEnv C H Γ) (e' : TEnv C H' Γ) :
    Prop :=
  ∀ (t : LTy) (i : Idx Γ t), (⟨t, i⟩ : (t : LTy) × Idx Γ t) ∉ xs →
    HEq (TEnv.get i e') (TEnv.get i e)

/-- **What a premise over a frame of locations says**: a formula, two of them,
or `{anon(F; xs)} φ`: `φ` in every state that differs from this one only at
the locations of `F` and the locals `xs` (KeY's `{heap := anon(heap, F, h')}`
for every `h'`). -/
inductive FrameFml (C : Contract) (Γ : Ctx) : Type where
  | fml (φ : Fml C Γ)
  | and (φ ψ : FrameFml C Γ)
  | anon (F : LoopFrame C Γ) (xs : List ((t : LTy) × Idx Γ t)) (φ : Fml C Γ)

/-- What a premise over a frame says at `σ`. -/
def FrameFml.holds (σ : State C Γ) : FrameFml C Γ → Prop
  | .fml φ => Solidity.holds σ φ
  | .and φ ψ => φ.holds σ ∧ ψ.holds σ
  | .anon F xs φ => ∀ τ : State C Γ, Keeps σ F σ τ → Outside xs σ.env τ.env → Solidity.holds τ φ

/-- `ψ` holds in every state. -/
def FrameFml.Valid (ψ : FrameFml C Γ) : Prop := ∀ σ, ψ.holds σ

/-! ## The premises -/

/-- One turn from any head: the invariant kept by the body where the
condition holds, the rest where it does not (`Premise.fml`'s `inv` past its
anonymisation). -/
def turn {Δ₀ Δ₁ Δ₂ Γ₂ Γ₀ : Ctx} (m : Modality) (J : Fml C Γ) (B : Option (Fml C Γ))
    (U : Upd C Γ Δ₁) (c c' : Fml C Δ₁) (hu : Ext Γ Δ₀) (hb : Ext Δ₀ Δ₁) (P : Prog C Δ₀ Δ₂)
    (post : Fml C Δ₀) (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) : Fml C Γ :=
  .imp (J.invHyp B) (.upd m U (.and
    (.imp c (.upd m (Upd.nil.pop hb)
      (.modalK m P (.pop .block P.ext .nil) (Fml.invPost m hu ω κ φ post B))))
    (.imp c' (.upd m (Upd.nil.pop (hu.trans hb)) (.modalK m ω κ φ)))))

/-- `whileInvariantBox`'s turn. -/
def boxTurn {Γ₂ Γ₀ : Ctx} (k : Nat) (J : Fml C Γ) (B : Option (Fml C Γ)) (c : Val C Γ .bool)
    (body : Prog C Γ Γ₁) (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) : Fml C Γ :=
  turn .box J B (Upd.nil.decl (fse k) (.val (p := .bool) c.lower))
    (.isBool (.pvV (p := .bool) .here) true) (.isBool (.pvV (p := .bool) .here) false)
    .refl (.push .refl) body J ω κ φ

/-- What a diamond's turn ends in: the invariant, and the variant smaller
where the loop goes on. -/
def variantPost (k : Nat) (I c : Val C Γ .bool) (d : Val C Γ .uint) (qs : List (LoopQ C Γ)) :
    Fml C (.val .uint :: Γ) :=
  .and (invFml I.up (qs.map LoopQ.up))
    (.upd .diamond (Upd.nil.decl (fse k) (.val (p := .bool) c.up.lower))
      (.imp (.isBool (.pvV (p := .bool) .here) true)
        (.and (.isBool (.app2 (.binop .le (p := .uint) rfl) (Tm.lit (p := .uint) ⟨0, rfl⟩)
            (d.up.up).lower) true)
          (.isBool (.app2 (.binop .lt (p := .uint) rfl) (d.up.up).lower
            (.pvV (p := .uint) (.there .here))) true))))

/-- `whileInvariantDiamond`'s turn: the variant read before the condition. -/
def diamondTurn {Γ₂ Γ₀ : Ctx} (k : Nat) (I c : Val C Γ .bool) (d : Val C Γ .uint)
    (qs : List (LoopQ C Γ)) (body : Prog C Γ Γ₁) (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀)
    (φ : Fml C Γ₀) : Fml C Γ :=
  turn .diamond (invFml I qs) none
    ((Upd.nil.decl (fie k) (.val (p := .uint) d.lower)).decl (fse k) (.val (p := .bool) c.lower))
    (.isBool (.pvV (p := .bool) .here) true) (.isBool (.pvV (p := .bool) .here) false)
    (.push .refl) (.push .refl) (body.wk up).2.2 (variantPost k I c d qs) ω κ φ

/-- **The premise of the box rule**: the invariant holds, and past
`{anon(F; xs)}` a turn keeps it. -/
def boxPremise {Γ₂ Γ₀ : Ctx} (F : LoopFrame C Γ) (k : Nat) (J : Fml C Γ) (B : Option (Fml C Γ))
    (c : Val C Γ .bool) (body : Prog C Γ Γ₁) (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀)
    (φ : Fml C Γ₀) : FrameFml C Γ :=
  .and (.fml (J.invHyp B)) (.anon F body.locals (boxTurn k J B c body ω κ φ))

/-- **The premise of the diamond rule**, with a variant. -/
def diamondPremise {Γ₂ Γ₀ : Ctx} (F : LoopFrame C Γ) (k : Nat) (I c : Val C Γ .bool)
    (d : Val C Γ .uint) (qs : List (LoopQ C Γ)) (body : Prog C Γ Γ₁) (ω : Prog C Γ Γ₂)
    (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) : FrameFml C Γ :=
  .and (.fml (invFml I qs)) (.anon F body.locals (diamondTurn k I c d qs body ω κ φ))

/-- The root rule's box premise is this one with its own anonymisation. -/
theorem loopStep_box {Γ₂ Γ₀ : Ctx} (k : Nat) (I c : Val C Γ .bool) (dec : Option (Val C Γ .uint))
    (brk : Bool) (qs : List (LoopQ C Γ)) (body : Prog C Γ Γ₁)
    {xs : List ((t : LTy) × Idx Γ t)} {hv : Option (List Name)} (hf : body.frame = some (xs, hv))
    (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) :
    (loopStep k .box (.inv I dec brk qs) c body).fml .box ω κ φ =
      .and ((invFml I qs).invHyp (loopBreak brk c))
        (Fml.anonHavoc xs hv (boxTurn k (invFml I qs) (loopBreak brk c) c body ω κ φ)) := by
  unfold loopStep
  rw [hf]
  rfl

/-- The root rule's diamond premise is this one with its own anonymisation. -/
theorem loopStep_diamond {Γ₂ Γ₀ : Ctx} (k : Nat) (I c : Val C Γ .bool) (d : Val C Γ .uint)
    (brk : Bool) (qs : List (LoopQ C Γ)) (body : Prog C Γ Γ₁)
    {xs : List ((t : LTy) × Idx Γ t)} {hv : Option (List Name)} (hf : body.frame = some (xs, hv))
    (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) :
    (loopStep k .diamond (.inv I (some d) brk qs) c body).fml .diamond ω κ φ =
      .and (invFml I qs) (Fml.anonHavoc xs hv (diamondTurn k I c d qs body ω κ φ)) := by
  unfold loopStep
  rw [hf]
  rfl

/-! ## The heads of the loop are in the frame -/

/-- A state has its own surroundings. -/
theorem Fixed.refl (σ : State C Γ) : Fixed σ σ := ⟨rfl, rfl⟩

/-- The locals the body does not write, as `Prog.locals` lists the others. -/
theorem Outside.of_agree {body : Prog C Γ Γ₁} {H H' : HTy} {e : TEnv C H Γ} {e' : TEnv C H' Γ}
    (h : TLocAgree 0 (Prog.writesAt 0 body) e e') : Outside body.locals e e' := by
  intro t i hi
  refine h t i (Nat.zero_le _) fun hw => hi ?_
  rw [Nat.sub_zero] at hw
  exact List.mem_filterMap.2 ⟨(t, i.toNat), hw, by simp only [Ctx.idx?_toNat, Option.map_some]⟩

/-- **A turn from a head of the loop ends in one**: outside `F`, read where
the loop starts, nothing changes. -/
theorem head_step {F : LoopFrame C Γ} {body : Prog C Γ Γ₁} (hF : body.admits F = true)
    {σ a : State C Γ} (hk : Keeps σ F σ a)
    (ha : TLocAgree 0 (Prog.writesAt 0 body) σ.env a.env) {o : Out C a.H Γ₁}
    (hb : Prog.run a body = .ok o) :
    Keeps σ F σ (o.st.drop body.ext) ∧
      TLocAgree 0 (Prog.writesAt 0 body) σ.env (o.st.drop body.ext).env := by
  unfold Prog.admits at hF
  split at hF
  · rename_i G hG
    obtain ⟨hk', ha'⟩ := Prog.run_foot body hG
      ((Rep.start σ).forget hk.heq_H ha) ((Fixed.refl σ).keeps hk) hb
    exact ⟨hk.trans ((hk'.of_covers hF).withEnv _), ha.trans (ha' 0)⟩
  · cases hF

/-! ## Soundness -/

/-- **The box rule is sound**: with a frame the body stays in, its premise
gives the loop and what follows it. -/
theorem loopFrameBox {Γ₂ Γ₀ : Ctx} (k : Nat) (a : LoopAnn C Γ) (J : Fml C Γ)
    {B : Option (Fml C Γ)} (c : Val C Γ .bool) (hB : BreakTest c B) (body : Prog C Γ Γ₁)
    {F : LoopFrame C Γ} (hF : body.admits F = true) (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀)
    (φ : Fml C Γ₀) (σ : State C Γ) (hp : (boxPremise F k J B c body ω κ φ).holds σ) :
    holds σ (.modal .box (.cons (.loop a c body) ω) κ φ) := by
  obtain ⟨hI0, hA⟩ := hp
  rw [holds_modal_iff, runSt_cons_frames]
  show Modality.afterRunTR .box _ (loopThen σ ω κ (TLoop.run
    (fun o : Out C σ.H Γ => (Prog.run o.st body).map
      fun o' => ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩)
    (fun o => c.evalT o.st) ⟨σ, List.prefix_refl _⟩))
  refine TLoop.run_induct
    (P := fun a : Out C σ.H Γ =>
      (Keeps σ F σ a.st ∧ TLocAgree 0 (Prog.writesAt 0 body) σ.env a.st.env ∧
        holds a.st (J.invHyp B)) ∨
      (c.evalT a.st = .ok false ∧
        Modality.afterRunTR .box (holds · φ) (loopThen σ ω κ (.ok a))))
    (Q := fun r => Modality.afterRunTR .box (holds · φ) (loopThen σ ω κ r))
    (.inl ⟨Keeps.refl σ, TLocAgree.refl _, hI0⟩) (fun a ha => ?_) ⟨trivial, nofun⟩
  rcases ha with ⟨hk, hag, hI⟩ | ⟨hc, hR⟩
  rotate_left
  · unfold TLoop.step
    dsimp only
    rw [hc]
    exact hR
  have hY := hA a.st hk (.of_agree hag) hI
  unfold TLoop.step
  dsimp only
  cases hc : c.evalT a.st with
  | error e =>
    refine ⟨trivial, fun h => ?_⟩
    cases h
    exact Val.evalT_noPanic a.st c hc
  | ok v =>
    have hcl : (Rhs.val (p := .bool) c.lower).eval a.st =
        some (LTy.VDen.ofT (H := a.st.H) (.val .bool) v) := by
      show c.lower.eval a.st = _
      exact Val.lower_eval_ok c a.st hc
    obtain ⟨hT, hF'⟩ := hY.of_lands (Upd.lands_decl (Upd.lands_nil a.st) (fse k) hcl)
    cases v with
    | false =>
      have hF' : holds a.st _ := Upd.afterT.of_lands (hF' ((holds_isBool_pvV _ _ _).2 rfl))
          (Upd.lands_pop_nil _ _)
      exact (holds_modal_iff a.st ω κ φ).1 (holds_modalK a.st ω κ φ hF')
    | true =>
      have hT' : holds a.st _ := Upd.afterT.of_lands (hT ((holds_isBool_pvV _ _ _).2 rfl))
          (Upd.lands_pop_nil _ _)
      have h' := (holds_modal_iff a.st body _ _).1 (holds_modalK a.st body _ _ hT')
      unfold Prog.runSt at h'
      dsimp only
      cases hb : Prog.run a.st body with
      | error e =>
        rw [hb] at h'
        exact ⟨trivial, fun h => h'.2 (by cases h; rfl)⟩
      | ok o =>
        rw [hb] at h'
        obtain ⟨hk', hag'⟩ := head_step hF hk hag hb
        cases B with
        | none => exact .inl ⟨hk', hag', h'.1⟩
        | some Bf =>
          obtain ⟨x, rfl, hx⟩ := hB _ rfl
          have hpost := h'.1
          by_cases hbk : holds (o.st.drop body.ext) (Fml.isBool (Tm.pvV (p := .bool) x) true)
          · refine .inr ⟨hx _ (by rw [← (holds_isBool_pvV x _ true).1 hbk]; rfl), ?_⟩
            have hr := (holds_upd_popNil .box .refl _ _).1
              (hpost.2 ((holds_upd_popNil .box .refl _ _).2 hbk))
            exact (holds_modal_iff _ ω κ φ).1 (holds_modalK _ ω κ φ hr)
          · exact .inl ⟨hk', hag',
              hpost.1 (fun hb' => hbk ((holds_upd_popNil .box .refl _ _).1 hb')), hbk⟩

/-- **The diamond rule is sound**: with a frame the body stays in and a
variant that decreases, its premise gives the loop, its end, and what follows
it. -/
theorem loopFrameDiamond {Γ₂ Γ₀ : Ctx} (k : Nat) (a : LoopAnn C Γ) (I c : Val C Γ .bool)
    (d : Val C Γ .uint) (qs : List (LoopQ C Γ)) (body : Prog C Γ Γ₁) {F : LoopFrame C Γ}
    (hF : body.admits F = true) (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀)
    (σ : State C Γ) (hp : (diamondPremise F k I c d qs body ω κ φ).holds σ) :
    holds σ (.modal .diamond (.cons (.loop a c body) ω) κ φ) := by
  obtain ⟨hI0, hA⟩ := hp
  rw [holds_modal_iff, runSt_cons_frames]
  show Modality.afterRunTR .diamond _ (loopThen σ ω κ (TLoop.run
    (fun o : Out C σ.H Γ => (Prog.run o.st body).map
      fun o' => ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩)
    (fun o => c.evalT o.st) ⟨σ, List.prefix_refl _⟩))
  suffices key : (∃ τ, TLoop.run
      (fun o : Out C σ.H Γ => (Prog.run o.st body).map
        fun o' => (⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩ : Out C σ.H Γ))
      (fun o => c.evalT o.st) ⟨σ, List.prefix_refl _⟩ = .ok τ ∧
        holds τ.st (Fml.modalK .diamond ω κ φ)) ∨ ∃ e, TLoop.run
      (fun o : Out C σ.H Γ => (Prog.run o.st body).map
        fun o' => (⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩ : Out C σ.H Γ))
      (fun o => c.evalT o.st) ⟨σ, List.prefix_refl _⟩ = .error e ∧ e = .exhausted by
    rcases key with ⟨τf, hrun, hG⟩ | ⟨e, hrun, rfl⟩
    · rw [hrun]
      exact (holds_modal_iff τf.st ω κ φ).1 (holds_modalK τf.st ω κ φ hG)
    · rw [hrun]
      exact ⟨rfl, nofun⟩
  refine TLoop.run_variant_or (X := fun e => e = .exhausted)
    (H := fun a : Out C σ.H Γ => Keeps σ F σ a.st ∧
      TLocAgree 0 (Prog.writesAt 0 body) σ.env a.st.env ∧ holds a.st (invFml I qs))
    (D := fun a : Out C σ.H Γ => (d.evalT a.st).map (·.1)) ?_
    ⟨Keeps.refl σ, TLocAgree.refl _, hI0⟩
  rintro a ⟨hk, hag, hI⟩
  have hY := hA a.st hk (.of_agree hag) hI
  have hglob : ((Upd.nil.decl (fie k) (.val (p := .uint) d.lower)).decl (fse k)
      (.val (p := .bool) c.lower)).globT a.st =
      ((d.lower.eval a.st).bind fun _ => some a.st.globG).bind fun g =>
        (c.lower.eval a.st).bind fun _ => some g := rfl
  cases hd : d.evalT a.st with
  | error e =>
    rw [Val.lower_eval_error d a.st hd] at hglob
    exact (hY.of_noExh hglob (Upd.exh_of_pushFree
      (by simp only [Upd.pushFree, Rhs.pushFree, Val.lower_pushFree, Bool.and_self]))).elim
  | ok dv =>
  cases hc : c.evalT a.st with
  | error e =>
    rw [Val.lower_eval_ok d a.st hd, Val.lower_eval_error c a.st hc] at hglob
    exact (hY.of_noExh hglob (Upd.exh_of_pushFree
      (by simp only [Upd.pushFree, Rhs.pushFree, Val.lower_pushFree, Bool.and_self]))).elim
  | ok cv =>
  have hdl : (Rhs.val (p := .uint) d.lower).eval a.st =
      some (LTy.VDen.ofT (H := a.st.H) (.val .uint) dv) := by
    show d.lower.eval a.st = _
    exact Val.lower_eval_ok d a.st hd
  have hcl : (Rhs.val (p := .bool) c.lower).eval a.st =
      some (LTy.VDen.ofT (H := a.st.H) (.val .bool) cv) := by
    show c.lower.eval a.st = _
    exact Val.lower_eval_ok c a.st hc
  obtain ⟨hT, hF'⟩ := hY.of_lands
    (Upd.lands_decl (Upd.lands_decl (Upd.lands_nil a.st) (fie k) hdl) (fse k) hcl)
  refine ⟨dv.1, by show (d.evalT a.st).map _ = _; rw [hd]; rfl, ?_, fun hc' => ?_, fun hc' => ?_⟩
  · cases cv
    · exact .inr rfl
    · exact .inl rfl
  · have hcv : cv = false := Except.ok.inj hc'
    subst hcv
    exact Upd.afterT.of_lands (hF' ((holds_isBool_pvV _ _ _).2 rfl)) (Upd.lands_pop_nil _ _)
  · have hcv : cv = true := Except.ok.inj hc'
    subst hcv
    have hT' : holds (a.st.push (t := .val .uint) dv) _ :=
      Upd.afterT.of_lands (hT ((holds_isBool_pvV _ _ _).2 rfl)) (Upd.lands_pop_nil _ _)
    have h' := (holds_modal_iff _ _ _ _).1 (holds_modalK _ _ _ _ hT')
    unfold Prog.runSt at h'
    rw [frames_pop_nil_run, State.push_lift,
      (TWkRel.drop (Prog.wk_over body up)
        (Prog.run_wk body up a.st
          ((dv, a.st.env) : TEnv C a.st.H (.val .uint :: Γ)))).eq_lifted] at h'
    cases hb : Prog.run a.st body with
    | error e =>
      rw [hb] at h'
      exact .inl ⟨e, rfl, h'.1⟩
    | ok o =>
      rw [hb] at h'
      obtain ⟨hI₁, hdec⟩ := h'.1
      let τ₀ : State C Γ := o.st.drop body.ext
      change holds (τ₀.push (t := .val .uint) dv) _ at hI₁ hdec
      have hIτ : holds τ₀ (invFml I qs) :=
        (invFml_up_holds (t := .val .uint) I qs τ₀ dv).1 hI₁
      obtain ⟨hkτ, hagτ⟩ := head_step hF hk hag hb
      refine .inr ⟨⟨τ₀, a.ext.trans o.ext⟩, rfl, ⟨hkτ, hagτ, hIτ⟩, fun hc₁ => ?_⟩
      change c.evalT τ₀ = _ at hc₁
      have hcu : c.up.evalT (τ₀.push (t := .val .uint) dv) = .ok true := by
        rw [Val.evalT_up]; exact hc₁
      have hcl₁ : (Rhs.val (p := .bool) c.up.lower).eval (τ₀.push (t := .val .uint) dv) =
          some (LTy.VDen.ofT (H := τ₀.H) (.val .bool) true) := by
        show c.up.lower.eval _ = _
        exact Val.lower_eval_ok _ _ hcu
      obtain ⟨hle, hlt⟩ := hdec.of_lands
        (Upd.lands_decl (Upd.lands_nil (τ₀.push (t := .val .uint) dv)) (fse k) hcl₁)
        ((holds_isBool_pvV _ _ _).2 rfl)
      cases hdx : d.evalT τ₀ with
      | error e =>
        -- the next head reads the variant, which halts there: no landing
        have hY' := hA τ₀ hkτ (.of_agree hagτ) hIτ
        have hglob' : ((Upd.nil.decl (fie k) (.val (p := .uint) d.lower)).decl (fse k)
            (.val (p := .bool) c.lower)).globT τ₀ =
            ((d.lower.eval τ₀).bind fun _ => some τ₀.globG).bind fun g =>
              (c.lower.eval τ₀).bind fun _ => some g := rfl
        rw [Val.lower_eval_error d τ₀ hdx] at hglob'
        exact (hY'.of_noExh hglob' (Upd.exh_of_pushFree
      (by simp only [Upd.pushFree,
          Rhs.pushFree, Val.lower_pushFree, Bool.and_self]))).elim
      | ok x =>
        have hd₂ : (d.up.up (t := .val .bool)).evalT
            ((τ₀.push (t := .val .uint) dv).push (t := .val .bool) true) = .ok x := by
          rw [Val.evalT_up, Val.evalT_up]; exact hdx
        have hle' := (holds_eq_of_eval (p := .bool) (x := decide ((0 : Int) ≤ x.1)) (by
          rw [Tm.eval_binop, Tm.eval_lit, Option.bind_some, Val.lower_eval_ok _ _ hd₂,
            binopT_some]; try rfl) rfl).1 hle
        have hlt' := (holds_eq_of_eval (p := .bool) (x := decide (x.1 < dv.1)) (by
          rw [Tm.eval_binop, Val.lower_eval_ok _ _ hd₂, Option.bind_some, Tm.eval_pvV,
            binopT_some]; try rfl) rfl).1 hlt
        have h₁ : (0 : Int) ≤ x.1 := of_decide_eq_true hle'
        have h₂ : x.1 < dv.1 := of_decide_eq_true hlt'
        exact ⟨x.1, by show (d.evalT τ₀).map _ = _; rw [hdx]; rfl, h₁, h₂⟩

end Solidity.LoopFrames
