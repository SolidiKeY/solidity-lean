import Solidity.Calculus.Surface

/-!
# Settled obligations

`Settled obls refuted`: every obligation in `obls` is derived by `⊢`, except
those listed in `refuted`, each of which is refuted (`¬ ⊢`).  None is left
pending.  A listed formula cannot also be derived, so the list is exactly the
set of obligations false in the model; the statement needs no comparison of
formulas, and a derivation is checked by its type alone.

`Solidity/Goals/SolkeyTaclets.lean` states it of each `taclets/` contract;
`Settled.cons_derived`, `Settled.cons_refuted` and `Settled.nil` build it one
obligation at a time, in the order of `N.problems`
(`Solidity/Taclets/RequireAssert/Settled.lean`).
-/

namespace Solidity.Taclets

open Solidity
open scoped Scoped

/-- Each obligation of `obls` listed in `refuted` or derived. -/
def Covered {C : Contract} (obls refuted : List (Fml C [])) : Prop :=
  ∀ φ ∈ obls, φ ∈ refuted ∨ (⊢ φ)

theorem Covered.nil {C : Contract} {refuted : List (Fml C [])} : Covered [] refuted :=
  fun _ h => nomatch h

theorem Covered.cons_derived {C : Contract} {φ : Fml C []} {obls refuted : List (Fml C [])}
    (h : ⊢ φ) (t : Covered obls refuted) : Covered (φ :: obls) refuted := by
  intro ψ hψ
  cases hψ with
  | head => exact .inr h
  | tail _ hψ => exact t ψ hψ

theorem Covered.cons_refuted {C : Contract} {φ : Fml C []} {obls refuted : List (Fml C [])}
    (h : φ ∈ refuted) (t : Covered obls refuted) : Covered (φ :: obls) refuted := by
  intro ψ hψ
  cases hψ with
  | head => exact .inl h
  | tail _ hψ => exact t ψ hψ

theorem Covered.append {C : Contract} {obls₁ obls₂ refuted : List (Fml C [])}
    (h₁ : Covered obls₁ refuted) (h₂ : Covered obls₂ refuted) :
    Covered (obls₁ ++ obls₂) refuted := by
  intro ψ hψ
  cases List.mem_append.mp hψ with
  | inl h => exact h₁ ψ h
  | inr h => exact h₂ ψ h

/-- Every obligation of `obls` derived, but those listed in `refuted`, each refuted. -/
def Settled {C : Contract} (obls refuted : List (Fml C [])) : Prop :=
  (∀ φ ∈ refuted, ¬ (⊢ φ)) ∧ Covered obls refuted

/-- With nothing refuted, settling is deriving every obligation. -/
theorem Settled.of_covered_nil {C : Contract} {obls : List (Fml C [])}
    (h : Covered obls []) : Settled obls [] :=
  ⟨fun _ h' => (nomatch h'), h⟩

theorem Settled.of_covered {C : Contract} {obls refuted : List (Fml C [])}
    (hr : ∀ φ ∈ refuted, ¬ (⊢ φ)) (h : Covered obls refuted) : Settled obls refuted :=
  ⟨hr, h⟩

end Solidity.Taclets
