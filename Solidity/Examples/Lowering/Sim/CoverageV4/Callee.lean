import Solidity.Correctness.Lowering.Sim.CoverageV4.Callee

namespace Solidity.Examples.Lowering.Sim.CoverageV4.Callee

open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.CoverageV4.Callee
open Solidity.Goals.Shrink.Lowering

/-- The witness is an ordinary (non-constructor) callee site. -/
example : CoverageV3.Callee.ordinaryBody.site =
    .callee AssociationV2.emptyDeclaration [] false false [] [] 0 := rfl

/-- Its emitted contract has an empty function table and empty caller placement. -/
example : CoverageV3.Callee.constructorEmitted.C.funs = [] ∧
    CoverageV3.Callee.constructorEmitted.Γ = [] := ⟨rfl, rfl⟩

/-- Production and acceptance at the goal-side boundary, under kernel totality only. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames CoverageV3.Callee.ordinaryBody
        CoverageV3.Callee.constructorEmitted ∧
      Accepted CoverageV3.Callee.constructorEmitted :=
  ⟨CoverageV3.Callee.ordinary_production hk, CoverageV3.Callee.constructor_accepted⟩

/-- No SameInput replacement is associated by `diagramV4`. -/
example : ¬ ∃ b' : Body, b'.SameInput CoverageV3.Callee.ordinaryBody ∧
    ∃ m, diagramV4.Assoc b' CoverageV3.Callee.constructorEmitted m := by
  rintro ⟨b', same, m, assoc⟩
  exact ordinary_no_sameInput b' same m assoc

/-- The ordinary-callee successor already covers this kind of site, so the
obstruction is specific to the fixed `diagramV4`. -/
example : diagramV4Ordinary.Assoc = DiagramV4.AssocOrdinary := rfl

#print axioms ordinary_empty_unassociated
#print axioms not_totalV2_v4
