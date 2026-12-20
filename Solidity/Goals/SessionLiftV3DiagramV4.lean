import Solidity.Goals.LoweringSessionV3
import Solidity.Goals.ElabKernelTotalV2
import Solidity.Correctness.Lowering.Sim.Match.DiagramV4

/-!
# The v3 session lift at `diagramV4`, with elaboration proved (option (c) gap)

The proof of `SessionLiftV3 diagramV4` may take facts about the `partial`
elaborator (`topBlock`, `elabStmtP`) as named hypotheses (H12149, SL4V3HYP).
This goal is that lift with none: every such hypothesis discharged, so it
depends on the elaborator kernel being total (`elabKernelTotalV2`).

The per-program premises `Origin.deploys` and `Origin.enters` stay in the
statement. They do not follow from the spelling alone: raw elaboration refuses
a call to a function declared later (`Syntax/Elab/Arms.lean`), and Source
accepts it.
-/

namespace Solidity.Goals

open Solidity.Goal

/-- **The v3 session lift at `diagramV4`**, under production names, with no
hypothesis about the elaborator. -/
@[goal Solidity.Correctness.Lowering.Sim.sessionLiftV3_diagramV4 "ls3v5-session-lift-elab-total" ←
    elabKernelTotalV2]
def sessionLiftV3DiagramV4 : Prop :=
  letI : FreshNames := Shrink.Lowering.productionNames
  Shrink.Lowering.SessionLiftV3 Correctness.Lowering.Sim.diagramV4

end Solidity.Goals
