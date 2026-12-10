import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Subframes

namespace Solidity.Examples.Lowering.Total.OperationOverflowSubframes

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- A failing child retains its recorded history and reached backing state
while restoring the original locals. -/
theorem failingChildEffects {E : Source.Env} {Γ Δ : Source.RCtx}
    (start : StageState E Γ) (locals : SLocals E.layout Δ)
    (visit : Visit E) (backing : Source.St E) (halt : StageHalt E) :
    let entry := start.withLocals locals
    let reached : StageState E Δ :=
      ({ entry with core := { entry.core with backing } } : StageState E Δ).record
        visit (.cut .beforeWrite) []
    let child : SM E Δ Unit := ExceptT.mk fun _ => (.error halt, reached)
    (SM.subLocals locals child).run start =
      (.error halt, reached.withLocals start.core.active.values) := by
  exact SM.subLocals_failure _ _ _ _ _ rfl

end Solidity.Examples.Lowering.Total.OperationOverflowSubframes

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms StageState.withLocals_twice
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms SM.subLocals_success
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms SM.subLocals_failure
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms SM.subLocals_state
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms SM.subLocals_liftSource
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowSubframes.failingChildEffects
