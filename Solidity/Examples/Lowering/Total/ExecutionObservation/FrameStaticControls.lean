import Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStatic
import Solidity.Semantics.StaticInvocation

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStaticControls

/-- `this.setFlag()` explicitly requests a static child frame. -/
def staticSelfCall : ExtCall flagRequest.contract [] :=
  ⟨.lit 7 rfl, "setFlag", [], .static, .unknown⟩

/-- The nonzero receiver is the actual current contract. -/
def selfState : State flagRequest.contract [] :=
  { State.init flagRequest.contract with tx := { selfAddress := ⟨7, rfl⟩ } }

private def fail : Prog flagRequest.contract [] [] := .cons .revert .nil

/-- Every failure continuation reverts, so success can only come from the child. -/
def selfTarget : Prog flagRequest.contract [] [] :=
  .cons (.tryCall staticSelfCall .nil .nil fail .none fail fail .nil flagTarget true) .nil

/-- The current intrinsic self-call path ignores the requested static mode. -/
theorem legacy_static_self_success : ∃ out, selfTarget.run selfState = .ok out := ⟨_, rfl⟩

/-- Inheriting the requested static mode refuses the same reached assignment.
Thus universal agreement with the old run and corrected static self execution
cannot both be required of this result. This is a boundary control, not new call glue. -/
theorem inherited_static_self_refusal :
    TRun.tryCall staticSelfCall .nil .refl TRun.nil
      .refl (fun _ => .error .revert) .none .refl (fun _ => .error .revert)
      .refl (fun _ => .error .revert) .nil .refl
      (FrameExecution.assign (StaticInvocation.inheritMode .call staticSelfCall.mode)
        (.root "flag" rfl) (.val (.simple (.bool true)))) true selfState = .error .revert := rfl

end Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStaticControls
