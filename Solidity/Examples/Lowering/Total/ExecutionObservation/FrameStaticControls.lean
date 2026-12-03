import Solidity.Examples.Lowering.Total.ExecutionObservation
import Solidity.Semantics.FrameExecution.Assignment
import Solidity.Semantics.Transient
import Solidity.Semantics.ContractWorld

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStaticControls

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
      (.val (.read (.root "flag" rfl))) σ = .error .revert := rfl

end Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStaticControls
