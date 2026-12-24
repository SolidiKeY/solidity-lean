import Solidity.Site.Playground.GoalProof.Transport.Map

/-! # Controls for the transport between contracts

The map keeps every constructor and drops a loop's annotation, and the results of
`GoalProof/Transport/` by name. -/

namespace Solidity.Site.Playground.GoalProof.Transport.Checks

open Solidity

variable {C : Contract} (fs : List (Name × FunDecl)) {Γ Γ₁ Γ₂ Γ₀ : Ctx}

/-- Whatever a loop's annotation, the mapped loop has none; its guard and body are mapped. -/
example (a : LoopAnn C Γ) (c : Val C Γ .bool) (P : Prog C Γ Γ₁) :
    stmt fs (.loop a c P) = .loop .auto (val fs c) (prog fs P) := rfl

example (m : Modality) (P : Prog C Γ Γ₁) (κ : Frames C Γ₁ Γ₀) (φ : Fml C Γ₀) :
    fml fs (.modal m P κ φ) = .modal m (prog fs P) (frames fs κ) (fml fs φ) := rfl

/-- Only the functions change. -/
example : (withFuns C fs).funs = fs ∧ (withFuns C fs).vars = C.vars := ⟨rfl, rfl⟩

end Solidity.Site.Playground.GoalProof.Transport.Checks
