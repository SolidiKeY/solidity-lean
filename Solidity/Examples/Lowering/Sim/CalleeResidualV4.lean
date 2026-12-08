import Solidity.Correctness.Lowering.Sim.Match.CalleeResidualV4
import Solidity.Examples.Lowering.Sim.ConstructorV4
import Solidity.Correctness.Lowering.Sim.Match.DiagramV4

/-! Identity controls reuse the existing constructor reconciliation; no duplicate
constructor producer or association interface is introduced. -/
namespace Solidity.Examples.Lowering.Sim.CalleeResidualV4
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering

example : ConstructorV4.constructorBody = CoverageV3.Callee.constructorBody := rfl
example : ConstructorV4.constructorDeclaration = CoverageV3.Callee.constructorDeclaration := rfl
example : ConstructorV4.constructorEmitted = CoverageV3.Callee.constructorEmitted := rfl

/-- Unconditional production on the consumer's exact constructor fixture. -/
theorem constructor_receipt :
    @ProductionV2 productionNames CoverageV3.Callee.constructorBody
      CoverageV3.Callee.constructorEmitted ∧ Accepted CoverageV3.Callee.constructorEmitted :=
  ⟨ConstructorV4.constructor_production, CoverageV3.Callee.constructor_accepted⟩

/-- Reuse the constructed witness, not a hypothesis asking for one. The existing
DiagramV4 export retains the same input, complete production and accepted result. -/
theorem constructor_correspondence :
    ∃ b : Body, b.SameInput CoverageV3.Callee.constructorBody ∧
      @ProductionV2 productionNames b CoverageV3.Callee.constructorEmitted ∧
      Accepted CoverageV3.Callee.constructorEmitted ∧
      ∃ m, diagramV4.Assoc b CoverageV3.Callee.constructorEmitted m := by
  obtain ⟨b, same, m, ⟨w⟩⟩ := ConstructorV4.constructor_witness
  exact DiagramV4.constructor_associated CoverageV3.Callee.constructorBody same w
    CoverageV3.Callee.constructor_accepted

#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.unusedParameter_no_witness
#print axioms constructor_receipt
#print axioms constructor_correspondence
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.residual_receipts
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.metadataFree_no_witness
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.unusedParameter_no_binding_map
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.metadataFree_no_association
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.unusedParameter_no_association
end Solidity.Examples.Lowering.Sim.CalleeResidualV4
