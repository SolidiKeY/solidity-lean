import Solidity.Goals.SessionLiftV3DiagramV4

/-! Checks of `sessionLiftV3DiagramV4`: its status and its statement. -/
namespace Solidity.Goals

/--
info: open Solidity.Goals.sessionLiftV3DiagramV4 ← Solidity.Correctness.Lowering.Sim.sessionLiftV3_diagramV4 blocked by [Solidity.Goals.elabKernelTotalV2] plan ls3v5-session-lift-elab-total
-/
#guard_msgs in
#roadmap_goal sessionLiftV3DiagramV4

example : sessionLiftV3DiagramV4 =
    (letI : FreshNames := Shrink.Lowering.productionNames;
      Shrink.Lowering.SessionLiftV3 Correctness.Lowering.Sim.diagramV4) := rfl

end Solidity.Goals
