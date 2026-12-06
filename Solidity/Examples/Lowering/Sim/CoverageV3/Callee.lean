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

end Solidity.Examples.Lowering.Sim.CoverageV3.Callee
