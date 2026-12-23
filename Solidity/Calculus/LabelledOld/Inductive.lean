import Solidity.Calculus.LabelledOld.Sound
import Solidity.Calculus.UpdRuleScoped

/-!
# An invariant proved on its own

Where the labelled invariant and the loop's condition are enough for the body
to keep it, whatever led to the loop, the body's goal is proved over any
state of the labels in scope, and the rest of the obligation has no program
under the loop's anonymising update.  `loopInductive` puts the two together;
`modalMono` and `holds_upd_mono` carry it to the obligation's front.
-/

namespace Solidity.LabelledOld

variable {C : Contract} {Γ Δ : Ctx}

/-- What follows a program, weakened: `[ P ] φ` from `[ P ] ψ` where `ψ → φ`. -/
theorem modalMono {P : Prog C Γ Δ} {φ ψ : Fml C Δ} (h : ∀ τ, holds τ ψ → holds τ φ) (σ : State C Γ)
    (hσ : holds σ (.modal .box P .nil ψ)) : holds σ (.modal .box P .nil φ) := by
  rw [holds_modal_iff] at hσ ⊢
  revert hσ
  cases (Prog.runSt σ P).bind (Frames.runSt · .nil) with
  | error => exact id
  | ok τ => exact fun hσ => ⟨h τ hσ.1, hσ.2⟩

/-- **`whileInvariantBox`, its body's goal proved apart**: from
`I → c → [ P ] I` at every state of the labels in scope, the loop's goal is
`I ∧ {anon(P)} (I → ¬c → φ)`. -/
theorem loopInductive {ι φ φ₁ : Fml C Δ} {c : Val C Δ .bool} {xs : List ((t : LTy) × Idx Δ t)}
    {hv : Option (List Name)} (hbody : ∀ τ : State C Δ, holds τ (.imp ι (.imp (.isBool c.lower true) φ₁)))
    (σ : State C Δ)
    (h : holds σ (.and ι (Fml.anonHavoc xs hv (.imp ι (.imp (.isBool c.lower false) φ))))) :
    holds σ (.and ι (Fml.anonHavoc xs hv (.imp ι (splitFml c φ₁ φ)))) := by
  refine ⟨h.1, ?_⟩
  have h₂ := h.2
  have e : ∀ X : Fml C Δ, Fml.anonHavoc xs hv X = ((Hyps.nil (Γ₀ := Δ)).anonHavoc xs hv).wrap X := fun X =>
    (Hyps.wrap_anonHavoc .nil xs hv X).symm
  rw [e] at h₂ ⊢
  refine Hyps.wrap_mono _ (φ := .imp ι (.imp (.isBool c.lower false) φ)) (fun τ hτ => ?_) σ h₂
  exact fun hι => ⟨hbody τ hι, hτ hι⟩

/-- Any state of the locals `Δ`, as a context: `∀ x₁ … xₙ`. -/
def anyState : (Δ : Ctx) → Hyps C [] Δ
  | [] => .nil
  | t :: Δ => (anyState Δ).bind .box (.user "x") t

/-- What is proved in the context `anyState Δ` holds at every state of `Δ`. -/
theorem holds_anyState : {Δ : Ctx} → {φ : Fml C Δ} → (∀ σ, holds σ ((anyState Δ).wrap φ)) →
    ∀ τ : State C Δ, holds τ φ
  | [], _, h, τ => h τ
  | _ :: _, _, h, τ =>
    Modality.forallB_all (holds_anyState (φ := .bind .box (.user "x") _ _) h (τ.withEnv τ.env.2)) τ.env.1

end Solidity.LabelledOld
