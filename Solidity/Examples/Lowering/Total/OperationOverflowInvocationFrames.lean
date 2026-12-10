import Solidity.Correctness.Lowering.Total.OperationOverflowReference.InvocationFrames

namespace Solidity.Examples.Lowering.Total.OperationOverflowInvocationFrames

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- The subcall leaves a saved caller capture intact and retains the allocation
of its own invocation identifier. -/
theorem nestedCaptureRestored {E : Source.Env} {Γ Δ Ξ : Source.RCtx} {τ : Source.STy}
    (start : StageState E Γ) (outerLocals : SLocals E.layout Δ)
    (innerLocals : SLocals E.layout Ξ)
    (capture : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal E.layout τ) :
    let parent := start.enterInvocation outerLocals
    let withCapture : StageState E Δ :=
      { parent with core := { parent.core with active := parent.core.active.capture capture } }
    (withCapture.enterInvocation innerLocals).leaveInvocation =
      some ⟨Δ, ⟨{ withCapture.core with nextInvocation := withCapture.core.nextInvocation + 1 },
        withCapture.length, withCapture.history⟩⟩ :=
  rfl

end Solidity.Examples.Lowering.Total.OperationOverflowInvocationFrames

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StateCore.invocationsWellFormed_ofSource
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StateCore.enterInvocation_wellFormed
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StateCore.enterInvocation_fresh
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StateCore.leaveInvocation_wellFormed
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StageState.leaveInvocation_enter
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StageState.leaveInvocation_top
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowInvocationFrames.nestedCaptureRestored
