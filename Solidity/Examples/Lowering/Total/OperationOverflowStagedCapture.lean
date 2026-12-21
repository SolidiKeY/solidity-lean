import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

namespace Solidity.Examples.Lowering.Total.OperationOverflowStagedCapture

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def uint8 : Source.IntTy := ⟨false, 8, by decide⟩

/-- The selected narrow observation uses the stored pending value, even when
it exceeds the original Source width. -/
theorem capturesPending256 {E : Source.Env} {Γ : Source.RCtx}
    (visit : Visit E) (prepared : PreparedValue E Γ (.int uint8))
    (start : StageState E Γ) :
    let wide : Source.Val E.layout (.int (nativeTy uint8)) := .int 256 (by decide)
    let input : PreparedValue E Γ (.int uint8) :=
      { prepared with value := .wideInt false wide }
    (SM.stageCheckedCapture visit input none false).run start =
      (.ok (some
          { prepared := input
            site := .capture ((.int uint8) :: start.core.active.captures.types) (.int uint8) .here
            checkType := uint8
            narrow := ⟨wide, none, false⟩ }),
        start.capturePrepared visit input) := by
  dsimp only
  have observed : nativeOperand (t := uint8)
      (SVal.wideInt false (.int 256 (by decide) : Source.Val E.layout (.int (native256 false)))) =
      some (.int 256 (by decide)) :=
    nativeOperand_sameSigned (t := uint8) _
  simp only [SM.stageCheckedCapture_run, observed, Option.map_some]

end Solidity.Examples.Lowering.Total.OperationOverflowStagedCapture

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StageState.capturePrepared_core
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StageState.capturePrepared_before
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StageState.capturePrepared_after
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StageState.capturePrepared_prefix
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms SM.stageCheckedCapture_run
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms SM.stageCheckedCapture_after_error
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowStagedCapture.capturesPending256
