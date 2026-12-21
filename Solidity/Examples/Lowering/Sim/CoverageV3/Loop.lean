import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Goals.LoweringDiagramV3

/-! Checks actual production, acceptance, caller placement and the fixed-diagram
overflow-scope obstruction, with axiom reports for its proofs. -/

namespace Solidity.Examples.Lowering.Sim.CoverageV3.Loop

open Solidity.Goals.Shrink.Lowering
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.CoverageV3.Loop

example : overflowBody.site = .loop := rfl
example : overflowBody.input.scope.unchecked = false := rfl
example : overflowBody.input.scope.overflow = some .checking := rfl
example : overflowEmitted.Γ = (request overflowBody overflowEmitted).context.ctx := rfl
example : overflowEmitted.output.names =
    (request overflowBody overflowEmitted).context.names := rfl
example : Accepted overflowEmitted := overflow_accepted
example (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames overflowBody overflowEmitted := overflow_production hk
example (hk : Solidity.Goals.elabKernelTotal) :
    ¬ @Diagram.TotalV2 productionNames diagramV3 := not_total hk

#print axioms overflow_production
#print axioms overflow_unassociated
#print axioms not_loop_total
#print axioms not_total

end Solidity.Examples.Lowering.Sim.CoverageV3.Loop
