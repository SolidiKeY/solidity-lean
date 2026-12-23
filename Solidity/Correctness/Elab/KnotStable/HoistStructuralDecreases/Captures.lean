import Solidity.Correctness.Elab.CaptureAtoms

/-! What the capture helpers return: an atom, or for a narrow capture the operand. -/
namespace Solidity.ElabAgree.HoistStructuralDecreases
open Semantics ElabControlProof ElabCaptureProof
variable (C : Contract) [FreshNames]

omit [FreshNames] in
/-- Weaken the bound of an observed result. -/
theorem obs_mono {β : Type} {x : ElabM β} {P Q : β → Prop} (h : Obs x P)
    (weaken : ∀ v, P v → Q v) : Obs x Q :=
  fun sc st m v st' m' run => weaken v (h sc st m v st' m' run)

/-- An ordinary capture leaves a literal, a Boolean or a name. -/
theorem captureExpr_atom (e : RawExpr) :
    Obs (captureExpr C e) (fun out => CaptureAtom out.2) := by
  unfold captureExpr
  extract_lets tail early
  have ht (u : PUnit) : Obs (tail u) (fun out => CaptureAtom out.2) := by
    dsimp only [tail]
    apply obs_any
    intro ⟨Γ, t⟩
    cases t <;> try (rename_i T _; cases T)
    all_goals repeat first
      | (with_reducible contradiction)
      | ((with_reducible apply obs_pure); exact Or.inr ⟨_, rfl⟩)
      | (with_reducible exact obs_throw)
      | ((with_reducible apply obs_any); intro x)
      | split
  have he (u : PUnit) : Obs (early u) (fun out => CaptureAtom out.2) := by
    dsimp only [early]
    repeat first
      | (with_reducible contradiction)
      | (with_reducible simpa only [pure_bind] using ht PUnit.unit)
      | ((with_reducible apply obs_pure); exact Or.inr ⟨_, rfl⟩)
      | ((with_reducible apply obs_any); intro x)
      | split
  change Obs (if (e.isLit || (e matches .bool _)) = true then _ else _) _
  by_cases lit : (e.isLit || (e matches .bool _)) = true
  · rw [if_pos lit]
    exact obs_pure (Or.inl ((by decide : ∀ a b c : Bool, (a || c) = true → (a || b || c) = true)
      _ _ _ lit))
  · rw [if_neg lit]
    simpa only [pure_bind] using he PUnit.unit

/-- A forced capture without an expected type leaves an atom as well. -/
theorem forceArg_atom (e : RawExpr) : Obs (forceArg C e) (fun out => CaptureAtom out.2) := by
  simp only [forceArg]
  change Obs (if (e.isLit || e.bytesLit?.isSome || (e matches .bool _)) = true
    then _ else _) _
  by_cases lit : (e.isLit || e.bytesLit?.isSome || (e matches .bool _)) = true
  · rw [if_pos lit]
    exact obs_pure (Or.inl lit)
  · rw [if_neg lit]
    simp only [pure_bind]
    apply obs_any
    intro ⟨Γ, t⟩
    cases t <;> try (rename_i T _; cases T)
    all_goals repeat first
      | exact captureExpr_atom C e
      | (apply obs_pure; exact Or.inr ⟨_, rfl⟩)
      | (apply obs_any; intro a)

/-- A narrow capture keeps the expression or names it. -/
theorem narrowCapture_shape (e : RawExpr) :
    Obs (narrowCapture C e) (fun out => out.2 = e ∨ ∃ x, out.2 = .name x) := by
  unfold narrowCapture
  apply obs_any
  intro Γ
  split
  · repeat first
      | (apply obs_pure; exact Or.inr ⟨_, rfl⟩)
      | (apply obs_any; intro a)
  · exact obs_pure (Or.inl rfl)

end Solidity.ElabAgree.HoistStructuralDecreases
