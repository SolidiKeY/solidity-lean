import Solidity.Correctness.Lowering.Total.OperationOverflowNarrowCapture

namespace Solidity.Examples.Lowering.Total.OperationOverflowNarrowCapture
open Solidity Semantics Checked Correctness.Panic

variable {C : Contract} {Γ : Ctx}

/-- The int8 check rejects values immediately beyond either signed endpoint. -/
theorem int8_captured_endpoints (σ : State C Γ) :
    let guard := signedCapturedRange (C := C) (Γ := Γ) 8 (by decide)
    guard.evalT (σ.push (t := .val .int) ⟨-129, by decide⟩) = .ok false ∧
    guard.evalT (σ.push (t := .val .int) ⟨-128, by decide⟩) = .ok true ∧
    guard.evalT (σ.push (t := .val .int) ⟨127, by decide⟩) = .ok true ∧
    guard.evalT (σ.push (t := .val .int) ⟨128, by decide⟩) = .ok false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [signedCapturedRange_eval] <;> rfl

/-- The same reached value keeps the production mode's precise false outcome. -/
theorem int8_captured_failure_modes (σ : State C Γ) :
    let guard := signedCapturedRange (C := C) (Γ := Γ) 8 (by decide)
    let reached := σ.push (t := .val .int) ⟨128, by decide⟩
    (capturedNarrowGuard { funs := [] } guard).runR reached = .error .revert ∧
    (capturedNarrowGuard { funs := [], overflow := some .checking } guard).runR reached = .error .panic ∧
    (capturedNarrowGuard { funs := [], overflow := some .checking, retainFailureData := true } guard).runR reached =
      .error (THalt.ofData (encodePanic 0x11)) ∧
    (capturedNarrowGuard { funs := [], overflow := some .ignoring, selfFrame := true } guard).runR reached =
      .error .exhausted := by
  dsimp only
  have failed := (int8_captured_endpoints σ).2.2.2
  exact ⟨capturedNarrowGuard_failure _ _ _ failed, capturedNarrowGuard_failure _ _ _ failed,
    capturedNarrowGuard_failure _ _ _ failed, capturedNarrowGuard_failure _ _ _ failed⟩

#print axioms narrowCapture_int_linked
#print axioms signedCapturedRange_eval
#print axioms capturedNarrowGuard_failure
#print axioms int8_captured_endpoints
#print axioms int8_captured_failure_modes

end Solidity.Examples.Lowering.Total.OperationOverflowNarrowCapture
