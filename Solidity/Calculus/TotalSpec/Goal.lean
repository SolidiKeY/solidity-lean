import Solidity.Goals.TotalSpecs

/-! `Solidity.Goals.totalFunctionSpecs`, proved from `TotalSpec/Basic.lean`
and `TotalSpec/Use.lean`. -/

namespace Solidity.TotalSpec

open Solidity

theorem isRevert_iff (e : THalt) : e.IsRevert ↔ (e = .revert ∨ ∃ d, e = .revertWith d) := by
  cases e <;> simp [THalt.IsRevert]

theorem totalFunctionSpecs_proof : Solidity.Goals.totalFunctionSpecs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C Γ rs Γ' ps Γf ret body req ens frame
    constructor
    · intro h
      exact ⟨h.normal, fun σ hq => by
        obtain ⟨e, he, hr⟩ := h.revert σ hq
        exact ⟨e, he, (isRevert_iff e).1 hr⟩⟩
    · rintro ⟨hn, hr⟩
      exact ⟨hn, fun σ hq => by
        obtain ⟨e, he, hr⟩ := hr σ hq
        exact ⟨e, he, (isRevert_iff e).2 hr⟩⟩
  · intro C Γ rs Γ' ps Γf ret body req ens frame h f args σ a ha hq
    obtain ⟨e, he, hr⟩ := h.revert.call_reverts f ha hq
    exact ⟨e, he, (isRevert_iff e).1 hr⟩
  · intro C Γ rs Γ' ps Γf Γ₂ Γ₀ H μ f args ret body ω κ φ req ens frame h hpre hpost hμ hw
    exact useTotalC h hpre hpost hμ hw
  · intro C Γ rs Γ' ps Γf Γ₂ Γ₀ H μ f args ret body ω κ φ req ens frame h hpre hpost hμ hw
    exact useTotalBoxC h hpre hpost hμ hw
  · intro C Γ rs Γ' ps Γf ret body req ens frame h
    exact h.box
  · intro C Γ rs Γ' ps Γf ret body req ens frame h
    have h' : ∀ σ : State C ps, ∃ e, Prog.run (ret.enterT σ).st body = .error e ∧ e.IsRevert :=
      fun σ => by
        obtain ⟨e, he, hr⟩ := h σ
        exact ⟨e, he, (isRevert_iff e).2 hr⟩
    exact ⟨FunContract.of_reverts h', fun ⟨σ, hq⟩ => TotalSpec.not_of_reverts σ hq (h' σ)⟩

end Solidity.TotalSpec
