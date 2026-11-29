import Solidity.Backend.CompilerTotalWideCommon
import Solidity.Backend.CompilerTotal

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Goals.AcceptedCoverage

/-- The core recognizer's entire domain survives public cascade selection,
with exact numeric refusal boundaries for both candidate and selected result. -/
theorem core_total : BranchTotal .core := branch_total .core

open Solidity.Evm Solidity.Evm.Compiler AbiWorld.PublicCompilerTotal

/-- Retain the intrinsic t0 domain and its original, stronger no-refusal result. -/
theorem progOk_preserved {C : Contract} {Γ Δ : Ctx} {P : Prog C Γ Δ}
    (hP : ProgOk [] P) (b : Nat) :
    core b P ∧ ∀ L frame, L ≤ Lmax →
      ∃ r, Compiler.compile b (Frag.init Γ) P = some r ∧
        Passes.WholeProgram.staticRefused r L frame = false := by
  obtain ⟨G, h, _⟩ := compile_core b (Matches.init Γ) hP
  refine ⟨?_, fun L frame hL => compiler_total C Γ Δ P hP b L frame hL⟩
  simp only [core, Recognized, candidate]
  split
  · rfl
  · next hn => simp only [h, reduceCtorEq] at hn

end Solidity.Backend.CompilerTotalWide
