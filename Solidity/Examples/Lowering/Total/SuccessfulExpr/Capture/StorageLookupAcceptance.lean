import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters

/-!
Five-export acceptance inventory for the storage-lookup capture prefix.
These references and axiom reports do not establish the parent lowerLoopsCorrect goal.
-/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.StorageLookupAcceptance

open Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

#check @RetainedBinding.storage_witness
#print axioms RetainedBinding.storage_witness
#check @storage_prefix_lookup
#print axioms storage_prefix_lookup
#check @storage_prefix_execution
#print axioms storage_prefix_execution
#check @storage_prefix_correspondence
#print axioms storage_prefix_correspondence
#check @storage_prefix_success
#print axioms storage_prefix_success

-- Reject transitive dependencies outside the existing logical trust surface.
open Lean Elab Command in
run_elab do
  for target in [``Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.RetainedBinding.storage_witness,
      ``Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.storage_prefix_lookup,
      ``Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.storage_prefix_execution,
      ``Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.storage_prefix_correspondence,
      ``Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.storage_prefix_success] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.StorageLookupAcceptance
