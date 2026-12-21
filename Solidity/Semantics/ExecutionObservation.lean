import Solidity.Semantics.Run

/-! Observations of the actual intrinsic result, without inventing post-state
for errors or conflating exhaustion with divergence. -/
namespace Solidity.ExecutionObservation

structure Observation (C : Contract) (H : HTy) (Γ : Ctx) where
  result : TRes (Out C H Γ)

def observe {C H Γ} (r : TRes (Out C H Γ)) : Observation C H Γ := ⟨r⟩







end Solidity.ExecutionObservation
