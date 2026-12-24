import Solidity.Goals.FineLoopFrames

/-! # `Solidity.Goals.fineLoopFrames`, proved -/

namespace Solidity.LoopFrames
open Solidity

/-- `Solidity.Goals.fineLoopFrames`, from the rules (`Rule.lean`), the frame
theorem (`Run.lean`), the kept values (`Kept.lean`, `KeptRule.lean`) and the loops
(`Witness.lean`). -/
theorem fineLoopFrames_sound : Solidity.Goals.fineLoopFrames := by
  refine ⟨?_, ?_, ?_, ?_, ⟨rfl, fun σ h => ?_⟩, ?_, ⟨rfl, aliasState, entryFrame_unsound⟩,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, fun σ h => ?_⟩, rfl, rfl⟩
  · intro C Γ Γ₁ Γ₂ Γ₀ F k I c dec brk qs body ω κ φ σ hF h
    exact loopFrameBox k _ (invFml I qs) c (breakTest_loopBreak brk c) body hF ω κ φ σ h
  · intro C Γ Γ₁ Γ₂ Γ₀ F k I c d brk qs body ω κ φ σ hF h
    exact loopFrameDiamond k _ I c d qs body hF ω κ φ σ h
  · intro C Γ Γ₁ F body σ o hF hr
    exact (head_step hF (Keeps.refl σ) (TLocAgree.refl _) hr).1
  · rintro C Γ F xs p v σ _ hv ⟨st, hp, e, rfl, hs, hm⟩ ho
    exact Val.kept_sound ⟨hs, hm, ho⟩ v hv
  · have hp : (plainPremise balancesF clearCond clearBody totalFact).holds σ :=
      plainPremise_holds rfl rfl h
    exact ⟨hp, plainBox_holds rfl hp⟩
  · exact ⟨zeroState, isOk_eq (by decide +kernel), rootPremise_fails.2⟩
  · exact plainBox_holds (F := xsF) rfl (plainPremise_holds rfl rfl h)

end Solidity.LoopFrames
