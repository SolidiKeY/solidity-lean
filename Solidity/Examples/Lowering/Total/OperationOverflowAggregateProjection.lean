import Solidity.Correctness.Lowering.Total.OperationOverflowReference.AggregateProjection

namespace Solidity.Examples.Lowering.Total.OperationOverflowAggregateProjection

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

private def uint8 : Source.IntTy := ⟨false, 8, by decide⟩

/-- A visible array element holding the native intermediate 256 prevents
ordinary projection of the entire uint8 array. -/
theorem pendingElementBlocksProjection {D : Source.Layout} {l} :
    let wide : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
        D (.int uint8) := .wideInt false (.int 256 (by decide))
    projectData (SData.array (l := l) (n := none) 1 (by simp) (fun _ => .val wide)) = none := by
  apply projectData_array_missing _ _ _ (0 : Fin 1)
  rfl

end Solidity.Examples.Lowering.Total.OperationOverflowAggregateProjection

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectData_iff
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectDataList_iff
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectData_array_missing
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowAggregateProjection.pendingElementBlocksProjection
