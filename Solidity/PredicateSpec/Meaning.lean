import Solidity.PredicateSpec.Translate
import Solidity.Calculus.SpecPredicates.Capture

/-!
# What a translation means

* `call_ok`: a call means the unfolded body under the translated arguments.
* `expr_ok`: a clause without calls means what it does today.
-/

namespace Solidity.PredicateSpec

open Solidity.SpecPred
open Solidity.LabelledOld (Label)

variable {C : Contract}

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => exact ⟨nofun, nofun⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩

theorem lift_ok {α : Type} {r : Except String α} {a : α} : lift r = .ok a ↔ r = .ok a := by
  cases r with
  | error => exact ⟨nofun, nofun⟩
  | ok => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- A core formula and its reading as a specification mean the same. -/
theorem ofFml_sem : {Γ : Ctx} → (φ : Fml C Γ) → {ψ : Form C Γ} → ofFml φ = .ok ψ →
    ∀ σ, ψ.sem (base σ) (.of σ) ↔ holds σ φ
  | _, .tt, _, h, _ => by cases h; exact Iff.rfl
  | _, .eq a b, _, h, σ => by
    cases h; simp only [Form.sem, rd_of]; exact Iff.rfl
  | _, .wellFormed s, _, h, σ => by
    cases h; simp only [Form.sem, rd_of]; exact Iff.rfl
  | _, .not φ, _, h, σ => by
    obtain ⟨_, h₁, h⟩ := bind_ok.1 h
    cases h; exact not_congr (ofFml_sem φ h₁ σ)
  | _, .and φ ψ, _, h, σ => by
    obtain ⟨_, h₁, h⟩ := bind_ok.1 h
    obtain ⟨_, h₂, h⟩ := bind_ok.1 h
    cases h; exact and_congr (ofFml_sem φ h₁ σ) (ofFml_sem ψ h₂ σ)
  | _, .imp φ ψ, _, h, σ => by
    obtain ⟨_, h₁, h⟩ := bind_ok.1 h
    obtain ⟨_, h₂, h⟩ := bind_ok.1 h
    cases h; exact imp_congr (ofFml_sem φ h₁ σ) (ofFml_sem ψ h₂ σ)
  | _, .all x p φ, _, h, σ => by
    obtain ⟨_, h₁, h⟩ := bind_ok.1 h
    cases h; exact forall_congr' fun v => ofFml_sem φ h₁ (σ.push (t := .val p) v)

/-- **A clause of `SpecExpr` means what it does today.** -/
theorem expr_ok {E : Env C} {sc : SpecCtx C} {Γ : NCtx} {e : SpecExpr} {ψ : Form C Γ.ctx}
    (h : (Clause.expr e).form E sc Γ = .ok ψ) :
    ∃ r φ, e.fml C sc = .ok r ∧ r Γ = .ok φ ∧ ∀ σ, holds σ ψ.toFml ↔ holds σ φ := by
  unfold Clause.form at h
  obtain ⟨r, hr, h⟩ := bind_ok.1 h
  obtain ⟨φ, hφ, h⟩ := bind_ok.1 h
  refine ⟨r, φ, lift_ok.1 hr, lift_ok.1 hφ, fun σ => (ψ.holds_toFml σ).trans (ofFml_sem φ h σ)⟩

/-! ## Calls -/

/-- **A translated call means its unfolded body under the translated
arguments**: in every state, and where these return, the body in the state
they give. -/
theorem call_ok {E : Env C} {sc : SpecCtx C} {Γ : NCtx} {P : String} {es : List SpecExpr}
    {φ : Form C Γ.ctx} (h : (Clause.call P es).form E sc Γ = .ok φ) :
    ∃ a θ, E.find P = some a ∧ bindCall sc Γ a.decl es = .ok θ ∧ φ = a.pred.call θ ∧
      (∀ σ, holds σ φ.toFml ↔ holds σ (a.pred.unfold θ).toFml) ∧
      ∀ σ st n e, θ.Binds σ st n e →
        (holds σ φ.toFml ↔ holds (frame σ st n e) a.pred.body.toFml) := by
  unfold Clause.form at h
  split at h
  · cases h
  · next a ha =>
    obtain ⟨θ, hθ, h⟩ := bind_ok.1 h
    cases h
    exact ⟨a, θ, ha, hθ, rfl, a.pred.holds_unfold θ, fun _ _ _ _ hb => a.pred.holds_call hb⟩

end Solidity.PredicateSpec
