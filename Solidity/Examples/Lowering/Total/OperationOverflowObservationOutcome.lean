import Solidity.Correctness.Lowering.Total.OperationOverflowReference.ObservationOutcome

namespace Solidity.Examples.Lowering.Total.OperationOverflowObservationOutcome

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def uint8 : Source.IntTy := ⟨false, 8, by decide⟩

/-- A reached return with an out-of-range staged local remains raw. -/
theorem pendingReturnBlocksOutcome {E : Source.Env} :
    let wide : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
        E.layout (.int uint8) := .wideInt false (.int 256 (by decide))
    projectOutcome (.ok (.ret (.cons wide .nil)) : StageOutcome E [.int uint8] []) = none := rfl

/-- Ordinary revert data is exact. The raw observation still exposes the full reached state. -/
theorem ordinaryRevertKeepsPayloadAndState {E : Source.Env} (data : Solidity.Roadmap.Bytes)
    (reached : StageState E []) :
    let r : StageResult E [] [] := (.error (.source (.revert data)), reached)
    (observe r).result.2 = reached ∧ projectOutcome r.1 = some (.error (.revert data)) ∧
      ¬ (observe r).TimedOut := by
  refine ⟨rfl, rfl, ?_⟩
  intro timeout
  cases timeout

end Solidity.Examples.Lowering.Total.OperationOverflowObservationOutcome

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms observe_injective
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectOutcome_embed
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectOutcome_exact
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectOutcome_timeout
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowObservationOutcome.pendingReturnBlocksOutcome
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowObservationOutcome.ordinaryRevertKeepsPayloadAndState
