import Solidity.Backend.CompilerTotalWideStructuralCore

/-! Preserve the original totality domain inside the structural eleven-family union. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Goals Solidity.Evm AbiWorld.PublicCompilerTotal
variable {C : Contract} {Γ Δ : Ctx}

/-- The unchanged original programs inhabit the eleven-family structural union. -/
theorem progOk_union {P : Prog C Γ Δ} (hP : ProgOk [] P) (b : Nat) :
    StructuralCoverage.Domain b P := ⟨.core, (progOk_preserved hP b).1⟩

/-- Reuse original totality through the published core embedding, with its premise intact. -/
theorem progOk_total_preserved {P : Prog C Γ Δ} (hP : ProgOk [] P) (b : Nat) :
    StructuralCoverage.Domain b P ∧ ∀ L frame, L ≤ Lmax →
      ∃ r, Compiler.compile b (Frag.init Γ) P = some r ∧
        Passes.WholeProgram.staticRefused r L frame = false :=
  ⟨progOk_union hP b, (progOk_preserved hP b).2⟩

end Solidity.Backend.CompilerTotalWide.Structural
