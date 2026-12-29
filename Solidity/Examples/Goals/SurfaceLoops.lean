import Solidity.Goals.Loops
import Solidity.Semantics.Surface.LowerCorrect

/-! The loop component of the finish line, checked in the verifier library, without the
compiler. -/

/-- info: proved Solidity.Goals.lowerLoopsCorrect ← Solidity.XProg.lowerLoops_correct plan ss4e-surface-lower-assembly -/
#guard_msgs in #roadmap_goal Solidity.Goals.lowerLoopsCorrect

/-- The goal, spelled out. -/
example : Solidity.Goals.lowerLoopsCorrect = ∀ (C : Solidity.Contract) (Γ Δ : Solidity.Ctx)
    (X : Solidity.XProg C Γ Δ) (s : Solidity.Stmt C Γ Γ) (σ : Solidity.State C Γ),
    X.lowerLoops = .ok s → s.run σ = X.runTop σ := rfl
