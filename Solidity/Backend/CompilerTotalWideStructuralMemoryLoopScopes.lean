import Solidity.Backend.CompilerTotalWideStructuralMemoryLoopScopesConverse
import Solidity.Goals.StructuralTotalWide
import Solidity.Backend.CompilerTotalWideCommon

/-! Independent scoped-loop language totality, public acceptance and exact refusal bounds. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Goals Solidity.Evm
variable {C : Contract} {Γ Δ : Ctx}

theorem memoryLoopScopes_domain_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .memoryLoopScopes b P ↔
      ∃ r, AcceptedCoverage.candidate .memoryLoopScopes b P = some r := by
  constructor
  · rintro ⟨L, hs⟩
    have h := hs.accepts
    rw [AliasEnv.toFrag_initial] at h
    obtain ⟨out, ho, _⟩ := h
    exact ⟨.memoryLoopScopes out, by simp only [AcceptedCoverage.candidate, ho, Option.map_some]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨out, ho, _⟩ := Option.map_eq_some_iff.mp hr
    have h := memoryLoopScopeProgSyntax_of (b := b) P (AliasEnv.initial Γ)
    rw [AliasEnv.toFrag_initial] at h
    exact ⟨_, h out ho⟩

theorem memoryLoopScopes_total : StructuralCoverage.BranchTotal .memoryLoopScopes := by
  intro C Γ Δ b P
  refine ⟨memoryLoopScopes_domain_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .memoryLoopScopes C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((memoryLoopScopes_domain_iff b P).mp hs))

end Solidity.Backend.CompilerTotalWide.Structural
