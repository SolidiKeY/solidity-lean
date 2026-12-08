import Solidity.Correctness.Lowering.Sim.Match.CalleeResidualV4.Constructor
import Solidity.Examples.Lowering.Sim.CalleeResidualV4

/-! Exact fixture correspondence and inhabited actual-production controls.
Kernel theorems below do not assume hk for inhabitation; the public conditional
receipts retain hk verbatim. No constructor association is manufactured. -/
namespace Solidity.Examples.Lowering.Sim.CalleeResidualV4.Constructor
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering
open CoverageV3.Callee

example : metadataFreeConstructorDeclaration =
    { constructorDeclaration with sourceDecl := none } := rfl
example : unusedParameterConstructorDeclaration =
    { constructorDeclaration with params := [("unused", .prim .bool)] } := rfl
example : metadataFreeConstructorBody =
    { constructorBody with
      site := .callee metadataFreeConstructorDeclaration [] true false [] [] 0 } := rfl
example : unusedParameterConstructorBody =
    { constructorBody with
      site := .callee unusedParameterConstructorDeclaration [] true false [] [] 0 } := rfl
example : metadataFreeConstructorBody.input = constructorBody.input := rfl
example : unusedParameterConstructorBody.input = constructorBody.input := rfl
example : constructorEmitted.Γ = [] ∧ constructorEmitted.output.names = [] := ⟨rfl, rfl⟩
example : constructorEmitted.output.program = ⟨[], .nil⟩ := rfl

/-- The published production premise is neither replaced nor strengthened. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames metadataFreeConstructorBody constructorEmitted ∧
    @ProductionV2 productionNames unusedParameterConstructorBody constructorEmitted ∧
    Accepted constructorEmitted :=
  Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.residual_receipts hk

/-- Inhabited actual run of the published metadataFree constructor, without a kernel-totality assumption. -/
theorem metadataFree_run :
    @ProductionV2 productionNames metadataFreeConstructorBody constructorEmitted := by
  letI : FreshNames := productionNames
  have produced := Solidity.Examples.Lowering.Sim.CalleeResidualV4.constructor_receipt.1
  have sameLowering :
      calleeBody constructorEmitted.C metadataFreeConstructorDeclaration [] true false [] =
        calleeBody constructorEmitted.C constructorDeclaration [] true false [] := by
    simp only [calleeBody, metadataFreeConstructorDeclaration, constructorDeclaration,
      List.map_nil, pure_bind, wrapMods_nil]
  refine ⟨⟨rfl, rfl, ?_⟩, produced.2⟩
  change (((calleeBody constructorEmitted.C metadataFreeConstructorDeclaration
    [] true false []).run _).run _).run _ = _
  rw [sameLowering]
  exact produced.1.2.2

/-- Inhabited actual run of the published unusedParameter constructor, without a kernel-totality assumption. -/
theorem unusedParameter_run :
    @ProductionV2 productionNames unusedParameterConstructorBody constructorEmitted := by
  letI : FreshNames := productionNames
  have produced := Solidity.Examples.Lowering.Sim.CalleeResidualV4.constructor_receipt.1
  have sameLowering :
      calleeBody constructorEmitted.C unusedParameterConstructorDeclaration [] true false [] =
        calleeBody constructorEmitted.C constructorDeclaration [] true false [] := by
    simp only [calleeBody, unusedParameterConstructorDeclaration, constructorDeclaration,
      List.map_nil, pure_bind, wrapMods_nil]
  refine ⟨⟨rfl, rfl, ?_⟩, produced.2⟩
  change (((calleeBody constructorEmitted.C unusedParameterConstructorDeclaration
    [] true false []).run _).run _).run _ = _
  rw [sameLowering]
  exact produced.1.2.2

/-- Both obstruction inputs inhabit production and the unchanged accepted fragment. -/
theorem inhabited_controls :
    (@ProductionV2 productionNames metadataFreeConstructorBody constructorEmitted ∧
      Accepted constructorEmitted) ∧
    (@ProductionV2 productionNames unusedParameterConstructorBody constructorEmitted ∧
      Accepted constructorEmitted) :=
  ⟨⟨metadataFree_run, constructor_accepted⟩, ⟨unusedParameter_run, constructor_accepted⟩⟩

-- Executable reconstruction controls are separate from the kernel production proofs.
#guard !(Solidity.Correctness.Lowering.Sim.ConstructorV4.produce
  Solidity.Examples.Lowering.Sim.ConstructorV4.bindingSite constructorEmitted.C
  metadataFreeConstructorDeclaration).isSome
#guard (Solidity.Correctness.Lowering.Sim.ConstructorV4.produce
  Solidity.Examples.Lowering.Sim.ConstructorV4.bindingSite constructorEmitted.C
  unusedParameterConstructorDeclaration).isSome

#print axioms metadataFree_run
#print axioms unusedParameter_run
#print axioms inhabited_controls
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.residual_receipts
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.metadataFree_refused
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_nonempty
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_no_binding_map
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.metadataFree_no_witness
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_no_witness
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.constructor_no_association
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.metadataFree_no_association
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_no_association
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.metadataFree_not_totalV2
#print axioms Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_not_totalV2

end Solidity.Examples.Lowering.Sim.CalleeResidualV4.Constructor
