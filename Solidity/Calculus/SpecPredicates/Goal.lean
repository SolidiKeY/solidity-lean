import Solidity.Goals.SpecPredicates

/-! `Solidity.Goals.specPredicates`, from `SpecPredicates/Rules.lean`. -/

namespace Solidity.SpecPred

open Solidity

theorem specPredicates_proof : Solidity.Goals.specPredicates :=
  fun _ _ _ =>
    ⟨fun P θ σ => P.holds_unfold θ σ,
     fun P _ _ _ _ _ h => P.holds_call h,
     fun P _ _ _ _ _ _ _ _ _ h₀ hn₀ h₁ hn₁ ha => P.holds_call ⟨h₁, hn₁, hn₀, h₀, ha⟩,
     fun φ s n σ => φ.holds_old s n σ,
     fun _ _ => ⟨fun _ _ => rfl, fun φ _ _ _ _ h => Form.holds_inst h φ⟩,
     fun _ _ _ => ⟨Form.unfoldAt?_iff, fun _ _ _ => Form.foldAt?_iff⟩,
     fun _ _ r _ K σ => K.fill_congr r.sound σ,
     fun L θ H φ => ⟨θ.holds_returnsF, useLemma L θ H φ⟩,
     fun _ _ _ hη φ σ h => applyOnPred hη φ σ h⟩

end Solidity.SpecPred
