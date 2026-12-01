import Solidity.Backend.CompilerTotalWideStructuralMemoryConverse
import Solidity.Goals.StructuralTotalWide
import Solidity.Backend.CompilerTotalWideCommon

/-! Independent finite-memory language totality, public acceptance and exact refusal bounds. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Goals Solidity.Evm
variable {C : Contract} {Γ Δ : Ctx}

theorem memory_domain_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .memory b P ↔
      ∃ r, AcceptedCoverage.candidate .memory b P = some r := by
  constructor
  · rintro ⟨L, hs⟩
    have h := hs.accepts
    rw [AliasEnv.toFrag_initial] at h
    obtain ⟨out, ho, _⟩ := h
    exact ⟨.memory out, by simp only [AcceptedCoverage.candidate, ho, Option.map_some]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨out, ho, _⟩ := Option.map_eq_some_iff.mp hr
    have h := finiteMemoryProgSyntax_of (b := b) P (AliasEnv.initial Γ)
    rw [AliasEnv.toFrag_initial] at h
    exact ⟨_, h out ho⟩

theorem memory_total : StructuralCoverage.BranchTotal .memory := by
  intro C Γ Δ b P
  refine ⟨memory_domain_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .memory C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((memory_domain_iff b P).mp hs))

end Solidity.Backend.CompilerTotalWide.Structural
