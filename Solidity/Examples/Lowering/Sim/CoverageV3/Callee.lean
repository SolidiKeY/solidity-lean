import Solidity.Correctness.Lowering.Sim.CoverageV3.Callee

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

end Solidity.Examples.Lowering.Sim.CoverageV3.Callee
