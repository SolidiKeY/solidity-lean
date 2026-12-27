import Solidity.Goals.SurfaceLoops
import Solidity.Semantics.Surface.LowerCorrect

open Solidity Solidity.Goals

/-- info: proved Solidity.Goals.lowerLoopsCorrectV2 ← Solidity.XProg.lowerLoops_correct plan ss4e-surface-lower-assembly -/
#guard_msgs in #roadmap_goal lowerLoopsCorrectV2

/-- The goal, spelled out. -/
example : lowerLoopsCorrectV2 = ∀ (C : Contract) (Γ Δ : Ctx) (X : XProg C Γ Δ)
    (s : Stmt C Γ Γ) (σ : State C Γ), X.lowerLoops = .ok s → s.run σ = X.runTop σ := rfl
