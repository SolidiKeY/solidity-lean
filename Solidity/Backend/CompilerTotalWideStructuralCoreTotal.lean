import Solidity.Goals.StructuralTotalWide
import Solidity.Backend.CompilerTotalWideStructuralCoreConverse
import Solidity.Backend.CompilerTotalWideCommon
import Solidity.Backend.CompilerTotal

/-! Core structural acceptance and preservation of the original totality domain. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Goals Solidity.Evm AbiWorld.PublicCompilerTotal

variable {C : Contract} {Γ Δ : Ctx}

/-- Independent core syntax describes exactly successful core recognition. -/
theorem core_domain_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .core b P ↔
      ∃ F, inFragP (Frag.init Γ) P = some F := by
  constructor
  · rintro ⟨L, e, h⟩
    exact ⟨AliasEnv.toFrag Δ L, by
      simpa only [AliasEnv.toFrag_initial] using h.accepts⟩
  · rintro ⟨F, h⟩
    obtain ⟨e, hs⟩ := coreProgSyntax_of (AliasEnv.initial Γ) P F (by
      simpa only [AliasEnv.toFrag_initial] using h)
    exact ⟨AliasEnv.ofFrag F, e, hs⟩

/-- Both directions retain the entire core language, independently of cascade priority. -/
theorem core_candidate_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .core b P ↔
      ∃ r, AcceptedCoverage.candidate .core b P = some r := by
  constructor
  · intro hs
    obtain ⟨F, hF⟩ := (core_domain_iff b P).mp hs
    simp only [AcceptedCoverage.candidate]
    split
    · exact ⟨_, rfl⟩
    · next hn => simp only [hF, reduceCtorEq] at hn
  · rintro ⟨r, hr⟩
    apply (core_domain_iff b P).mpr
    simp only [AcceptedCoverage.candidate] at hr
    split at hr
    · next F hF => exact ⟨F, hF⟩
    · cases hr

/-- Candidate and selected results each satisfy their exact H1658 boundary. -/
theorem core_structural_total : StructuralCoverage.BranchTotal .core := by
  intro C Γ Δ b P
  refine ⟨core_candidate_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .core C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((core_candidate_iff b P).mp hs))

/-- The unchanged original syntax domain embeds into the new core domain. -/
theorem progOk_core {P : Prog C Γ Δ} (hP : ProgOk [] P) (b : Nat) :
    StructuralCoverage.BranchDomain .core b P := by
  obtain ⟨F, h, _⟩ := hP.frag (Frag.init Γ) (Matches.init Γ)
  exact (core_domain_iff b P).mpr ⟨F, h⟩

/-- The same original programs inhabit the eleven-family structural union. -/
theorem progOk_union {P : Prog C Γ Δ} (hP : ProgOk [] P) (b : Nat) :
    StructuralCoverage.Domain b P := ⟨.core, progOk_core hP b⟩

/-- Reuse the original totality theorem without changing its resource premise. -/
theorem progOk_total_preserved {P : Prog C Γ Δ} (hP : ProgOk [] P) (b : Nat) :
    StructuralCoverage.Domain b P ∧ ∀ L frame, L ≤ Lmax →
      ∃ r, Compiler.compile b (Frag.init Γ) P = some r ∧
        Passes.WholeProgram.staticRefused r L frame = false :=
  ⟨progOk_union hP b, fun L frame hL => compiler_total C Γ Δ P hP b L frame hL⟩

end Solidity.Backend.CompilerTotalWide.Structural
