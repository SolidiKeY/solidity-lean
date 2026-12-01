import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyConverse
import Solidity.Goals.StructuralTotalWide
import Solidity.Backend.CompilerTotalWideCommon

/-! Independent storage-copy language totality, public acceptance and exact refusal bounds. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Goals Solidity.Evm
variable {C : Contract} {Γ Δ : Ctx}

theorem memoryCopy_domain_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .memoryCopy b P ↔
      ∃ r, AcceptedCoverage.candidate .memoryCopy b P = some r := by
  constructor
  · rintro ⟨L, hs⟩
    have h := hs.accepts
    rw [AliasEnv.toFrag_initial] at h
    obtain ⟨out, ho, _⟩ := h
    exact ⟨.memoryCopy out, by simp only [AcceptedCoverage.candidate, ho, Option.map_some]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨out, ho, _⟩ := Option.map_eq_some_iff.mp hr
    have h := memoryCopyProgSyntax_of (b := b) P (AliasEnv.initial Γ)
    rw [AliasEnv.toFrag_initial] at h
    exact ⟨_, h out ho⟩

theorem memoryCopy_total : StructuralCoverage.BranchTotal .memoryCopy := by
  intro C Γ Δ b P
  refine ⟨memoryCopy_domain_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .memoryCopy C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((memoryCopy_domain_iff b P).mp hs))

end Solidity.Backend.CompilerTotalWide.Structural
