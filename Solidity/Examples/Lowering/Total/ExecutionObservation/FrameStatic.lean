import Solidity.Examples.Lowering.Total.ExecutionObservation
import Solidity.Semantics.FrameExecution.Assignment
import Solidity.Semantics.Transient
import Solidity.Semantics.ContractWorld
import Solidity.Semantics.StaticInvocation

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStatic

open Solidity.Correctness.Lowering.Total

/-- `if (false) { flag = true; }` retains the real resolved write in Source. -/
def source : SourceProgram :=
  { flagSource with items := .stmt (.ifThen (.bool false) (.block flagSource.items)) .nil }

/-- The actual Source execution inherits the static frame of the flag example. -/
def input : SourceExecution source :=
  ⟨(flagInput true).glob, (flagInput true).frame, (flagInput true).nps,
    (flagInput true).placeholder, (flagInput true).initial,
    (flagInput true).plan, (flagInput true).calldataKnown⟩

/-- An unselected write succeeds in an actual static Source frame unchanged. -/
theorem source_static_success :
    input.result 12 = (.ok (.normal .nil), input.initial) := rfl

/-- Matching intrinsic syntax retains the write in the unselected branch. -/
def target : Prog flagRequest.contract [] [] :=
  .cons (.ite (.simple (.bool false)) flagTarget .nil) .nil

/-- The existing empty-body guard refuses even this unselected write. -/
theorem emptyBody_rejects : ContractWorld.emptyBody target = false := rfl

/-- The existing entry-wide mutability guard also refuses this shape. -/
theorem ordinaryAllowed_rejects :
    Transient.Program.ordinaryAllowed { static := true } .nonpayable target = false := rfl

/-- Existing branch selection only invokes the empty branch, so the new
assignment guard is never reached. This is a combinator control, not run glue. -/
theorem selected_empty (σ : State flagRequest.contract []) :
    TRun.ite (.simple (.bool false)) .refl
      (FrameExecution.assign .static (.root "flag" rfl) (.val (.simple (.bool true))))
      .refl TRun.nil σ = .ok ⟨σ, List.prefix_refl _⟩ := rfl

/-- A reached static root write is refused even when the value is unchanged. -/
theorem noop_write_refused (σ : State flagRequest.contract []) :
    FrameExecution.assign .static (.root "flag" rfl)
      (.val (.read (.root "flag" rfl))) σ = .error .revert :=
  FrameExecution.assign_static_reached _ _ σ _ _ rfl rfl

/-- Ordinary `flag = true` preserves the full existing assignment result. -/
theorem ordinary_assignment (σ : State flagRequest.contract []) :
    FrameExecution.assign .call (.root "flag" rfl) (.val (.simple (.bool true))) σ =
      TRun.assign (.root "flag" rfl) (.val (.simple (.bool true))) σ :=
  congrFun (FrameExecution.assign_call _ _) σ

private def failingRhs : Src flagRequest.contract [] (.prim .bool) :=
  .val (.binop .eqB (p := .uint) rfl rfl
    (.binop .div rfl rfl (.simple (.lit 1 rfl)) (.simple (.lit 0 rfl)))
    (.simple (.lit 0 rfl)))

/-- `flag = (1 / 0 == 0)` retains the existing intrinsic RHS error.
This control uses Run.lean, whose TRes.ofOpt maps arithmetic failure to revert. -/
theorem rhs_failure_before_write (σ : State flagRequest.contract []) :
    FrameExecution.assign .static (.root "flag" rfl) failingRhs σ = .error .revert :=
  FrameExecution.assign_static_rhs_error _ _ σ .revert rfl

private def unsetLocation :
    Loc flagRequest.contract [.alias (.array (.prim .bool))] (.prim .bool) :=
  .index (.arr .dyn) (.alias .here) (.simple (.lit 0 rfl))

/-- `unsetAlias[0] = true` retains location failure after a successful RHS. -/
theorem location_failure_before_write (σ : State flagRequest.contract []) :
    FrameExecution.assign .static unsetLocation (.val (.simple (.bool true)))
      (σ.push (t := .alias (.array (.prim .bool))) none) = .error .revert :=
  FrameExecution.assign_static_location_error _ _ _ _ .revert rfl rfl

/-- `++x` is an actual local update in a static Source frame. Static mode
restricts effects, not successful execution of every nonempty body. -/
def localInput : SourceExecution incrementSource :=
  { incrementInput with frame := { incrementInput.frame with static := true } }

open Source.SemanticsExamples in
/-- The selected local update succeeds and retains the complete Source state. -/
theorem source_static_local_success :
    localInput.result 12 =
      (.ok (.normal (.cons (.int 2 (by decide)) .nil)), (.nil, localInput.initial.2)) := rfl

/-- Reading `flag` into a local uses the existing typed local-update step.
This equation is a primitive control, not a framed-program interpreter. -/
theorem read_local_success (σ : State flagRequest.contract [.val .bool]) :
    TRun.assignLocal .here (.read (.root "flag" rfl)) σ =
      .ok ⟨σ.setLocal .here ((σ.storage.get (f := "flag") rfl).view), List.prefix_refl _⟩ := rfl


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


/-- Even this one actual self-call input rules out simultaneous old-run
agreement and static refusal. Universal ordinary agreement implies this instance;
this obstruction does not define a replacement interpreter or weaken either law. -/
theorem ordinary_inherited_static_incompatible
    (candidate : (σ : State flagRequest.contract []) →
      TRes (Out flagRequest.contract σ.H []))
    (ordinary : candidate selfState = selfTarget.run selfState)
    (refuses : candidate selfState = .error .revert) : False := by
  obtain ⟨out, success⟩ := legacy_static_self_success
  rw [ordinary, success] at refuses
  cases refuses

end Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStatic
