import Solidity.Backend.CompilerTotalWideStructuralCoreTotal
import Solidity.Backend.CompilerTotalWideStructuralMemory
import Solidity.Backend.CompilerTotalWideStructuralReferenceArrays
import Solidity.Backend.CompilerTotalWideStructuralObjects
import Solidity.Backend.CompilerTotalWideStructuralConstruction
import Solidity.Backend.CompilerTotalWideStructuralMemoryLoops
import Solidity.Backend.CompilerTotalWideStructuralMemoryLoopScopes
import Solidity.Backend.CompilerTotalWideStructuralCalls
import Solidity.Backend.CompilerTotalWideStructuralCallsNormalize
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopy
import Solidity.Backend.CompilerTotalWideStructuralFixed
import Solidity.Backend.CompilerTotalWideStructuralCopyConstruction

/-! Exact independent eleven-family coverage. Domains impose no numeric resource
premise or branch-priority exclusion. Static refusal remains conditional. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Goals Solidity.Evm
variable {C : Contract} {Γ Δ : Ctx}

theorem all_branches_total (family : AcceptedCoverage.Branch) : StructuralCoverage.BranchTotal family := by
  cases family with
  | core => exact core_total
  | memory => exact memory_total
  | referenceArrays => exact referenceArrays_total
  | objects => exact objects_total
  | construction => exact construction_total
  | memoryLoops => exact memoryLoops_total
  | memoryLoopScopes => exact memoryLoopScopes_total
  | memoryCalls => exact memoryCalls_total
  | memoryCopy => exact memoryCopy_total
  | fixedMemory => exact fixedMemory_total
  | copyConstruction => exact copyConstruction_total

/-- The structural union equals the frozen cascade domain, proved family by family. -/
theorem structural_domain_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.Domain b P ↔ AcceptedCoverage.Domain b P := by
  constructor
  · rintro ⟨family, hs⟩
    exact ⟨family, Option.isSome_iff_exists.mpr ((all_branches_total family C Γ Δ b P).1.mp hs)⟩
  · rintro ⟨family, hs⟩
    exact ⟨family, (all_branches_total family C Γ Δ b P).1.mpr (Option.isSome_iff_exists.mp hs)⟩

theorem structural_acceptance_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.Domain b P ↔ ∃ result, Compiler.compile b (Frag.init Γ) P = some result := by
  rw [structural_domain_iff, CompilerTotalWide.domain_iff, Option.isSome_iff_exists]

/-- Both directions describe the selected result even when earlier candidates overlap. -/
theorem structural_resource_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.Domain b P ↔ ∃ result, Compiler.compile b (Frag.init Γ) P = some result ∧
      ∀ L frame, Passes.WholeProgram.staticRefused result L frame = false ↔
        AcceptedCoverage.Fits result L frame := by
  constructor
  · intro hs
    obtain ⟨result, hr⟩ := (structural_acceptance_iff b P).mp hs
    exact ⟨result, hr, CompilerTotalWide.static_iff result⟩
  · rintro ⟨result, hr, _⟩
    exact (structural_acceptance_iff b P).mpr ⟨result, hr⟩

end Solidity.Backend.CompilerTotalWide.Structural

namespace Solidity.Backend
open CompilerTotalWide.Structural

/-- Exact frozen structural goal; the original compilerTotalWide is unchanged. -/
theorem compiler_structural_total_wide : Solidity.Goals.compilerStructuralTotalWide := by
  refine ⟨all_branches_total, ?_, ?_⟩
  · intro C Γ Δ b P; exact structural_resource_iff b P
  · intro C Γ Δ b P hp; exact (progOk_preserved hp b).1

end Solidity.Backend
