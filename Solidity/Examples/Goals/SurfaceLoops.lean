import Solidity.Goals.Loops
import Solidity.Semantics.Surface.LowerCorrect

/-! The loop component of the finish line, checked in the verifier library, without the
compiler. -/

open Solidity Solidity.Goals

/-- info: proved Solidity.Goals.lowerLoopsCorrect ← Solidity.XProg.lowerLoops_correct plan ss4e-surface-lower-assembly -/
#guard_msgs in #roadmap_goal lowerLoopsCorrect

/-- The goal, spelled out. -/
example : lowerLoopsCorrect = ∀ (C : Contract) (Γ Δ : Ctx) (X : XProg C Γ Δ)
    (s : Stmt C Γ Γ) (σ : State C Γ), X.lowerLoops = .ok s → s.run σ = X.runTop σ := rfl
