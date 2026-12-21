import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Syntax.Elab.MeasureV2

/-!
Seven-export acceptance inventory for structural body-path coverage.
These references and axiom reports do not establish decoding, Source association,
execution refinement, or the parent lowerLoopsCorrect goal.
-/
namespace Solidity.Examples.Lowering.Total.FullDomain.BodyPathsAcceptance

open Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths

#check @edges
#print axioms edges
#check @mem_edges
#print axioms mem_edges
#check @children
#print axioms children
#check @mem_children_iff
#print axioms mem_children_iff
#check @child_mem_blocks
#print axioms child_mem_blocks
#check @enumerate
#print axioms enumerate
#check @mem_enumerate_iff
#print axioms mem_enumerate_iff

-- Reject transitive dependencies outside the existing logical trust surface.
open Lean Elab Command in
run_elab do
  for target in [``Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths.edges,
      ``Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths.mem_edges,
      ``Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths.children,
      ``Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths.mem_children_iff,
      ``Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths.child_mem_blocks,
      ``Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths.enumerate,
      ``Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.BodyPaths.mem_enumerate_iff] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.Lowering.Total.FullDomain.BodyPathsAcceptance
