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
    holds σ (.modal .box (.cons (.loop a c body) ω) κ φ) :=
  holds_loop_box_of_heads k a J c body σ hB
    (R := fun τ => Keeps σ F σ τ ∧ TLocAgree 0 (Prog.writesAt 0 body) σ.env τ.env)
    ⟨Keeps.refl σ, TLocAgree.refl _⟩
    (hstep := fun h hb => head_step hF h.1 h.2 hb) ω κ φ hp.1
    fun τ h => hp.2 τ h.1 (.of_agree h.2)

/-- **The diamond rule is sound**: with a frame the body stays in and a
variant that decreases, its premise gives the loop, its end, and what follows
it. -/
theorem loopFrameDiamond {Γ₂ Γ₀ : Ctx} (k : Nat) (a : LoopAnn C Γ) (I c : Val C Γ .bool)
    (d : Val C Γ .uint) (qs : List (LoopQ C Γ)) (body : Prog C Γ Γ₁) {F : LoopFrame C Γ}
    (hF : body.admits F = true) (ω : Prog C Γ Γ₂) (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀)
    (σ : State C Γ) (hp : (diamondPremise F k I c d qs body ω κ φ).holds σ) :
    holds σ (.modal .diamond (.cons (.loop a c body) ω) κ φ) :=
  holds_loop_diamond_of_heads k a I c d qs body σ
    (R := fun τ => Keeps σ F σ τ ∧ TLocAgree 0 (Prog.writesAt 0 body) σ.env τ.env)
    ⟨Keeps.refl σ, TLocAgree.refl _⟩
    (hstep := fun h hb => head_step hF h.1 h.2 hb) ω κ φ hp.1
    fun τ h => hp.2 τ h.1 (.of_agree h.2)

end Solidity.LoopFrames
