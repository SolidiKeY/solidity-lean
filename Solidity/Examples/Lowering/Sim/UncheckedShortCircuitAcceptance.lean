import Solidity.Lowering.V07.ShortCircuit
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2

/-!
Five-export acceptance inventory for the unchecked short-circuit simulation.
These references and axiom reports do not establish public producer selection,
Source/production correspondence, or the parent loweringBySimulationV3 goal.
-/
namespace Solidity.Examples.Lowering.Sim.UncheckedShortCircuitAcceptance

open Correctness.Lowering.Sim.UncheckedShortCircuit

#check @statement
#print axioms statement
#check @target_fuel
#print axioms target_fuel
#check @transport
#print axioms transport
#check @source_small
#print axioms source_small
#check @simulates
#print axioms simulates

-- Reject transitive dependencies outside the existing logical trust surface.
open Lean Elab Command in
run_elab do
  for target in [``Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit.statement,
      ``Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit.target_fuel,
      ``Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit.transport,
      ``Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit.source_small,
      ``Solidity.Correctness.Lowering.Sim.UncheckedShortCircuit.simulates] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.Lowering.Sim.UncheckedShortCircuitAcceptance
