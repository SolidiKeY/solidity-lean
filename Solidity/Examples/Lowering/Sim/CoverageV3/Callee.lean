import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Goals.LoweringDiagramV3

namespace Solidity.Examples.Lowering.Sim.CoverageV3.Callee

open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.CoverageV3.Callee
open Solidity.Goals.Shrink.Lowering

/-- The counterexample really selects the constructor parameter. -/
example : constructorBody.site =
    .callee constructorDeclaration [] true false [] [] 0 := rfl

/-- Production and acceptance use the goal-side boundary, without decoding assumptions. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames constructorBody constructorEmitted ∧
      Accepted constructorEmitted :=
  ⟨constructor_production hk, constructor_accepted⟩

/-- The caller placement is empty and the callee return slots are retained. -/
example : constructorEmitted.Γ = [] ∧ constructorEmitted.output.names = [] ∧
    constructorBody.input.returnSlots = some [] := ⟨rfl, rfl, rfl⟩

/-- No existential replacement of the Source program repairs this run. -/
example : ¬ ∃ b' : Body, b'.SameInput constructorBody ∧
    ∃ m, diagramV3.Assoc b' constructorEmitted m := by
  rintro ⟨b', same, m, assoc⟩
  exact constructor_no_sameInput b' same m assoc

#print axioms constructor_production
#print axioms constructor_no_sameInput
#print axioms not_totalV2

/-- The ordinary fixture retains accepted actual production with an empty
function table; this is not a constructor-only obstruction. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    ordinaryBody.site = .callee AssociationV2.emptyDeclaration [] false false [] [] 0 ∧
      constructorEmitted.C.funs = [] ∧
      @ProductionV2 productionNames ordinaryBody constructorEmitted ∧
      Accepted constructorEmitted :=
  ⟨rfl, rfl, ordinary_production hk, constructor_accepted⟩

/-- No SameInput source repair provides the old binding's required table entry. -/
example : ¬ ∃ b' : Body, b'.SameInput ordinaryBody ∧
    ∃ m, diagramV3.Assoc b' constructorEmitted m := by
  rintro ⟨b', same, m, assoc⟩
  exact ordinary_no_sameInput b' same m assoc

#print axioms ordinary_production
#print axioms ordinary_no_sameInput

/-- Missing metadata still gives actual accepted production, not an excluded input. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    metadataFreeDeclaration.sourceDecl = none ∧
      @ProductionV2 productionNames metadataFreeBody constructorEmitted ∧
      Accepted constructorEmitted :=
  ⟨rfl, metadataFree_production hk, constructor_accepted⟩

/-- The unused header is genuinely nonempty while the actual caller context is empty. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    unusedParameterDeclaration.params = [("unused", .prim .bool)] ∧
      unusedParameterDeclaration.sourceDecl = AssociationV2.emptyDeclaration.sourceDecl ∧
      constructorEmitted.Γ = [] ∧
      @ProductionV2 productionNames unusedParameterBody constructorEmitted ∧
      Accepted constructorEmitted :=
  ⟨rfl, rfl, rfl, unusedParameter_production hk, constructor_accepted⟩

/-- No choice of slot map embeds even the single Boolean header into this target. -/
example : ¬ Nonempty (Solidity.Lowering.V07.ContextMap [.bool] constructorEmitted.Γ) := by
  rintro ⟨m⟩
  exact nonempty_context_no_empty_map .bool [] m

#print axioms metadataFree_production
#print axioms unusedParameter_production
#print axioms nonempty_context_no_empty_map

/-- The metadata-free case is a real accepted constructor, not an ordinary callee. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    metadataFreeConstructorDeclaration.sourceDecl = none ∧
      metadataFreeConstructorBody.site =
        .callee metadataFreeConstructorDeclaration [] true false [] [] 0 ∧
      @ProductionV2 productionNames metadataFreeConstructorBody constructorEmitted ∧
      Accepted constructorEmitted :=
  ⟨rfl, rfl, metadataFreeConstructor_production hk, constructor_accepted⟩

/-- The constructor retains its unused header and metadata with empty target placement. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    unusedParameterConstructorDeclaration.params = [("unused", .prim .bool)] ∧
      unusedParameterConstructorDeclaration.sourceDecl = constructorDeclaration.sourceDecl ∧
      unusedParameterConstructorBody.site =
        .callee unusedParameterConstructorDeclaration [] true false [] [] 0 ∧
      constructorEmitted.Γ = [] ∧ constructorEmitted.output.names = [] ∧
      @ProductionV2 productionNames unusedParameterConstructorBody constructorEmitted ∧
      Accepted constructorEmitted :=
  ⟨rfl, rfl, rfl, rfl, rfl, unusedParameterConstructor_production hk, constructor_accepted⟩

/-- The metadata-free constructor keeps an empty header and caller placement. -/
example : metadataFreeConstructorDeclaration.params = [] ∧
    constructorEmitted.Γ = [] ∧ constructorEmitted.output.names = [] :=
  ⟨rfl, rfl, rfl⟩

/-- The fixed diagram rejects every SameInput repair of the metadata-free constructor.
This supplies no constructive coverage for a replacement diagram. -/
theorem metadataFreeConstructor_no_sameInput :
    ¬ ∃ b' : Body, b'.SameInput metadataFreeConstructorBody ∧
      ∃ m, diagramV3.Assoc b' constructorEmitted m := by
  rintro ⟨b', same, m, assoc⟩
  exact constructor_unassociated b' constructorEmitted _ _ _ _ _ _ same.1 m assoc

/-- Retaining an unused header does not repair association with the fixed diagram.
This does not require the actual caller context to contain the header parameter. -/
theorem unusedParameterConstructor_no_sameInput :
    ¬ ∃ b' : Body, b'.SameInput unusedParameterConstructorBody ∧
      ∃ m, diagramV3.Assoc b' constructorEmitted m := by
  rintro ⟨b', same, m, assoc⟩
  exact constructor_unassociated b' constructorEmitted _ _ _ _ _ _ same.1 m assoc

#print axioms metadataFreeConstructor_no_sameInput
#print axioms unusedParameterConstructor_no_sameInput

#print axioms metadataFreeConstructor_production
#print axioms unusedParameterConstructor_production

end Solidity.Examples.Lowering.Sim.CoverageV3.Callee
