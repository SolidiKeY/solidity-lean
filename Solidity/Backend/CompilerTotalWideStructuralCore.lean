import Solidity.Goals.StructuralTotalWide
import Solidity.Backend.CompilerTotalWideStructuralCoreConverse
import Solidity.Backend.CompilerTotalWideCore

/-! Structural core branch totality, including the original intrinsic fragment. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Goals Solidity.Evm
variable {C : Contract} {Γ Δ : Ctx}

theorem core_domain_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .core b P ↔
      ∃ r, AcceptedCoverage.candidate .core b P = some r := by
  constructor
  · rintro ⟨L, e, hs⟩
    have hr := hs.accepts
    simp only [AliasEnv.toFrag_initial] at hr
    simp only [AcceptedCoverage.candidate]
    split
    · exact ⟨_, rfl⟩
    · next hn => simp only [hr, reduceCtorEq] at hn
  · rintro ⟨r, hr⟩
    simp only [AcceptedCoverage.candidate] at hr
    split at hr
    next G hg =>
      obtain ⟨e, hs⟩ := coreProgSyntax_of (AliasEnv.initial Γ) P G (by
        simpa only [AliasEnv.toFrag_initial] using hg)
      exact ⟨AliasEnv.ofFrag G, e, hs⟩
    next => cases hr

/-- The independent core language has both recognition directions and both exact refusal bounds. -/
theorem core_total : StructuralCoverage.BranchTotal .core := by
  intro C Γ Δ b P
  refine ⟨core_domain_iff b P, ?_⟩
  intro h
  exact CompilerTotalWide.branch_total .core C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((core_domain_iff b P).mp h))

/-- Preserve the original ProgOk inclusion and its stronger no-refusal guarantee unchanged. -/
theorem progOk_preserved {P : Prog C Γ Δ} (hP : AbiWorld.PublicCompilerTotal.ProgOk [] P)
    (b : Nat) : StructuralCoverage.BranchDomain .core b P ∧
      ∀ L frame, L ≤ Lmax → ∃ r, Compiler.compile b (Frag.init Γ) P = some r ∧
        Passes.WholeProgram.staticRefused r L frame = false := by
  obtain ⟨hr, total⟩ := CompilerTotalWide.progOk_preserved hP b
  exact ⟨(core_domain_iff b P).mpr (Option.isSome_iff_exists.mp hr), total⟩

end Solidity.Backend.CompilerTotalWide.Structural
