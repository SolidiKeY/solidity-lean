import Solidity.Backend.CompilerTotalWideStructuralCallsConverse
import Solidity.Backend.CompilerTotalWideCommon

/-! Independent guarded calls-domain equivalence and exact H1658 bounds. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Goals Solidity.Evm
variable {C : Contract} {Γ Δ : Ctx}

theorem memoryCalls_domain_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .memoryCalls b P ↔
      ∃ r, AcceptedCoverage.candidate .memoryCalls b P = some r := by
  constructor
  · rintro ⟨L, hs, hz⟩
    have h := hs.accepts
    rw [AliasEnv.toFrag_initial, ← calls_compile_eq] at h
    obtain ⟨out, ho, _⟩ := h
    exact ⟨.memoryCalls out hz, by simp only [AcceptedCoverage.candidate, dif_pos hz, ho, Option.map_some]⟩
  · rintro ⟨r, hr⟩
    by_cases hz : Evm.Prog.pushes P = 0
    · simp only [AcceptedCoverage.candidate, dif_pos hz] at hr
      obtain ⟨out, ho, _⟩ := Option.map_eq_some_iff.mp hr
      have h := memoryCallsAtDepthSyntax_of (b := b) (n := sourceCallHeight P) P (AliasEnv.initial Γ)
      rw [AliasEnv.toFrag_initial, ← calls_compile_eq] at h
      exact ⟨_, h out ho, hz⟩
    · simp only [AcceptedCoverage.candidate, dif_neg hz, reduceCtorEq] at hr

theorem memoryCalls_total : StructuralCoverage.BranchTotal .memoryCalls := by
  intro C Γ Δ b P
  refine ⟨memoryCalls_domain_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .memoryCalls C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((memoryCalls_domain_iff b P).mp hs))

end Solidity.Backend.CompilerTotalWide.Structural
