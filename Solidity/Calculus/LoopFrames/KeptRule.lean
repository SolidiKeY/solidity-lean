import Solidity.Calculus.LoopFrames.Rule
import Solidity.Calculus.ProvesSound

/-!
# The loop rules with a kept fact, in the formulas of the calculus

The premises of `loopFrameBox` and `loopFrameDiamond` as formulas
(`loopFrameBox_kept`, `loopFrameDiamond_kept`): the root anonymisation
`{anon(xs)} {storage := anon(storage, roots, ·)}`, with a fact the frame keeps
(`Val.kept`) assumed past it.  For a frame with memory locations, the turn is
shown in every state where the fact holds (`loopFrameBox_mem`,
`loopFrameDiamond_mem`).
-/

namespace Solidity.LoopFrames

variable {C : Contract} {Γ Γ₁ : Ctx}

/-! ## A fact shown before the loop -/

/-- `v`, to be shown of a state: it evaluates, to `true`
(`{se1 := bank.total == t} se1 = TRUE`). -/
def factNow (k : Nat) (K : Val C Γ .bool) : Fml C Γ :=
  .upd .diamond (Upd.nil.decl (fse k) (.val (p := .bool) K.lower))
    (.isBool (.pvV (p := .bool) .here) true)

/-- `factNow` says that the value evaluates to `true`. -/
theorem factNow_eval {k : Nat} {K : Val C Γ .bool} {σ : State C Γ} (h : holds σ (factNow k K)) :
    K.evalT σ = .ok true := by
  have hglob : (Upd.nil.decl (fse k) (.val (p := .bool) K.lower)).globT σ =
      (K.lower.eval σ).bind fun _ => some σ.globG := rfl
  cases hK : K.evalT σ with
  | error e =>
    rw [Val.lower_eval_error K σ hK] at hglob
    exact (Upd.afterT.of_noExh h hglob (Upd.exh_of_pushFree (by
      simp only [Upd.pushFree, Rhs.pushFree, Val.lower_pushFree, Bool.and_self]))).elim
  | ok b =>
    have hl : (Rhs.val (p := .bool) K.lower).eval σ =
        some (LTy.VDen.ofT (H := σ.H) (.val .bool) b) := by
      show K.lower.eval σ = _
      exact Val.lower_eval_ok K σ hK
    have := h.of_lands (Upd.lands_decl (Upd.lands_nil σ) (fse k) hl)
    exact congrArg Except.ok ((holds_isBool_pvV _ _ _).1 this)

/-! ## The premises in the formulas of the calculus -/

/-- The state variables a frame is in, as the root anonymisation takes them:
`none`, any storage, where a location starts at an alias. -/
def LoopFrame.roots (F : LoopFrame C Γ) : Option (List Name) :=
  F.store.foldr (fun l acc => match l.2.base, acc with
    | .root r, some L => some (if r ∈ L then L else r :: L)
    | _, _ => none) (some [])

/-- Every storage location of the frame starts at one of its roots. -/
theorem roots_mem {F : LoopFrame C Γ} {L : List Name} (h : F.roots = some L) :
    ∀ l ∈ F.store, ∃ r ∈ L, l.2.base = .root r := by
  obtain ⟨S, M⟩ := F
  unfold LoopFrame.roots at h
  dsimp only at h ⊢
  induction S generalizing L with
  | nil => intro l hl; cases hl
  | cons x S ih =>
    rw [List.foldr_cons] at h
    split at h
    · rename_i r L' hb hL'
      cases h
      have sub : ∀ q ∈ L', q ∈ (if r ∈ L' then L' else r :: L') := by
        intro q hq; split
        · exact hq
        · exact List.mem_cons_of_mem _ hq
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · refine ⟨r, ?_, hb⟩
        split
        · assumption
        · exact List.mem_cons_self
      · obtain ⟨q, hq, e⟩ := ih hL' l hl
        exact ⟨q, sub q hq, e⟩
    · cases h

/-- What the root anonymisation reaches, a frame with no memory location
reaches. -/
theorem holds_of_roots {F : LoopFrame C Γ} (hM : F.mem = []) {xs : List ((t : LTy) × Idx Γ t)}
    {σ τ : State C Γ} (hk : Keeps σ F σ τ) (ho : Outside xs σ.env τ.env) {ψ : Fml C Γ}
    (h : holds σ (Fml.anonHavoc xs F.roots ψ)) : holds τ ψ := by
  obtain ⟨st, hp, e, rfl, hs, hm⟩ := hk
  obtain rfl := hm.same hM
  refine holds_anonHavoc (σ := σ) (τ := σ.reframe st σ.heap e) (μ := .nonpayable)
    (W := xs.map fun x => (x.1, x.2.toNat))
    (fun t i hi => ?_) ⟨rfl, HEq.rfl, fun h => absurd rfl h, rfl, fun h => absurd rfl h⟩
    (fun t i _ hi => ho t i fun hx => hi (List.mem_map.2 ⟨_, hx, rfl⟩)) ?_ h
  · obtain ⟨⟨u, j⟩, hj, hji⟩ := List.mem_map.1 hi
    obtain ⟨rfl, hji⟩ := Prod.mk.inj hji
    exact Idx.toNat_inj j i hji ▸ hj
  · cases hr : F.roots with
    | none => trivial
    | some L => exact ⟨hs.framed L (roots_mem hr), rfl, rfl⟩

/-- **`{anon(F; xs)} ψ` from the root anonymisation**, a kept fact assumed
past it. -/
theorem holds_anon_of_roots {F : LoopFrame C Γ} (hM : F.mem = [])
    {xs : List ((t : LTy) × Idx Γ t)} {K : Val C Γ .bool} (hK : K.kept F xs = true)
    {σ : State C Γ} (h₀ : K.evalT σ = .ok true) {ψ : Fml C Γ}
    (h : holds σ (Fml.anonHavoc xs F.roots (.imp (fact K) ψ))) :
    (FrameFml.anon F xs ψ).holds σ :=
  fun _ hk ho => holds_of_roots hM hk ho h (keptFact hK hk ho h₀)

/-- **`{anon(F; xs)} ψ` from `ψ` in every state where the kept fact holds**:
for a frame with memory locations too. -/
theorem holds_anon_of_valid {F : LoopFrame C Γ} {xs : List ((t : LTy) × Idx Γ t)}
    {K : Val C Γ .bool} (hK : K.kept F xs = true) {σ : State C Γ} (h₀ : K.evalT σ = .ok true)
    {ψ : Fml C Γ} (h : ∀ τ, holds τ (.imp (fact K) ψ)) : (FrameFml.anon F xs ψ).holds σ :=
  fun τ hk ho => h τ (keptFact hK hk ho h₀)

section Rules

variable {Γ₂ Γ₀ : Ctx} {H : Hyps C [] Γ} {I c : Val C Γ .bool} {dec : Option (Val C Γ .uint)}
  {d : Val C Γ .uint} {brk : Bool} {qs : List (LoopQ C Γ)} {body : Prog C Γ Γ₁}
  {ω : Prog C Γ Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀}

/-- **The box rule with a kept fact**, its premise a formula of the calculus:
the fact and the invariant now, and past the root anonymisation the turn,
with the fact assumed and not to be shown again. -/
theorem loopFrameBox_kept (k : Nat) (F : LoopFrame C Γ) (K : Val C Γ .bool)
    (h : Fml.Valid (H.wrap (.and (.and (factNow k K) ((invFml I qs).invHyp (loopBreak brk c)))
      (Fml.anonHavoc body.locals F.roots
        (.imp (fact K) (boxTurn k (invFml I qs) (loopBreak brk c) c body ω κ φ))))))
    (hF : body.admits F = true := by rfl) (hK : K.kept F body.locals = true := by rfl)
    (hM : F.mem = [] := by rfl) :
    Fml.Valid (H.wrap (.modal .box (.cons (.loop (.inv I dec brk qs) c body) ω) κ φ)) := by
  intro σ
  refine H.wrap_mono (fun τ hτ => ?_) σ (h σ)
  exact loopFrameBox k _ (invFml I qs) c (breakTest_loopBreak brk c) body hF ω κ φ τ
    ⟨hτ.1.2, holds_anon_of_roots hM hK (factNow_eval hτ.1.1) hτ.2⟩

/-- **The diamond rule with a kept fact**, its premise a formula of the
calculus. -/
theorem loopFrameDiamond_kept (k : Nat) (F : LoopFrame C Γ) (K : Val C Γ .bool)
    (h : Fml.Valid (H.wrap (.and (.and (factNow k K) (invFml I qs))
      (Fml.anonHavoc body.locals F.roots
        (.imp (fact K) (diamondTurn k I c d qs body ω κ φ))))))
    (hF : body.admits F = true := by rfl) (hK : K.kept F body.locals = true := by rfl)
    (hM : F.mem = [] := by rfl) :
    Fml.Valid (H.wrap
      (.modal .diamond (.cons (.loop (.inv I (some d) brk qs) c body) ω) κ φ)) := by
  intro σ
  refine H.wrap_mono (fun τ hτ => ?_) σ (h σ)
  exact loopFrameDiamond k _ I c d qs body hF ω κ φ τ
    ⟨hτ.1.2, holds_anon_of_roots hM hK (factNow_eval hτ.1.1) hτ.2⟩

/-- **The box rule with a kept fact, for any frame**, memory locations in it
too: the turn shown in every state where the fact holds
(`Fml.allCtx` closes it, `holds_allCtx`). -/
theorem loopFrameBox_mem (k : Nat) (F : LoopFrame C Γ) (K : Val C Γ .bool)
    (h₀ : Fml.Valid (H.wrap (.and (factNow k K) ((invFml I qs).invHyp (loopBreak brk c)))))
    (h : ∀ τ, holds τ (.imp (fact K) (boxTurn k (invFml I qs) (loopBreak brk c) c body ω κ φ)))
    (hF : body.admits F = true := by rfl) (hK : K.kept F body.locals = true := by rfl) :
    Fml.Valid (H.wrap (.modal .box (.cons (.loop (.inv I dec brk qs) c body) ω) κ φ)) := by
  intro σ
  refine H.wrap_mono (fun τ hτ => ?_) σ (h₀ σ)
  exact loopFrameBox k _ (invFml I qs) c (breakTest_loopBreak brk c) body hF ω κ φ τ
    ⟨hτ.2, holds_anon_of_valid hK (factNow_eval hτ.1) h⟩

/-- **The diamond rule with a kept fact, for any frame.** -/
theorem loopFrameDiamond_mem (k : Nat) (F : LoopFrame C Γ) (K : Val C Γ .bool)
    (h₀ : Fml.Valid (H.wrap (.and (factNow k K) (invFml I qs))))
    (h : ∀ τ, holds τ (.imp (fact K) (diamondTurn k I c d qs body ω κ φ)))
    (hF : body.admits F = true := by rfl) (hK : K.kept F body.locals = true := by rfl) :
    Fml.Valid (H.wrap
      (.modal .diamond (.cons (.loop (.inv I (some d) brk qs) c body) ω) κ φ)) := by
  intro σ
  refine H.wrap_mono (fun τ hτ => ?_) σ (h₀ σ)
  exact loopFrameDiamond k _ I c d qs body hF ω κ φ τ
    ⟨hτ.2, holds_anon_of_valid hK (factNow_eval hτ.1) h⟩

end Rules

end Solidity.LoopFrames
