import Solidity.Correctness.Lowering.Sim.SessionLiftV4.HashFree
import Solidity.Goals.LoweringDiagramV3

/-! The counterexample applies to the diagram quantified in the registered goal. -/
namespace Solidity.Examples.Lowering.Sim.SessionLiftV4

open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.SessionLiftV4
open Solidity.Goals.Shrink.Lowering

example : letI : FreshNames := productionNames; ¬ SessionLift diagramV4 :=
  not_sessionLift_diagramV4

theorem not_loweringBySimulationV3 : ¬ Solidity.Goals.loweringBySimulationV3 := by
  rintro ⟨_, D, _, _, _, lift⟩
  exact sessionLift_refuted D lift

end Solidity.Examples.Lowering.Sim.SessionLiftV4
