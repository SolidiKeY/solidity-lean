import Solidity.Tools.Goal
import Solidity.Goals.LoweringDiagram
import Solidity.Goals.LoweringSession
import Solidity.Goals.IntrinsicSession
import Solidity.Goals.IntrinsicStorage

/-!
# The lowering shrink goal

* `loweringBySimulation` (`Solidity.Correctness.Lowering.Sim.lowering_producer`):
  ONE forward simulation diagram over the actual production lowering
  (`lowerLoops` then `lowerReturns`, as `calleeBody` sequences them, and the
  standalone `lowerLoops none` sites) then the actual elaborator (`elabStmtsP`,
  `SProg.chain`) with its fresh-name state, on t0's accepted fragment
  (`PublicCompilerTotal.ProgOk []`): initial/final matching, stuttering,
  progress, source determinacy, a backward diagram, fresh-state soundness and
  coverage of every fragment production run.

Session level (option A, sg1-restate-lowering-goal): `Shrink.Lowering.SessionLift`
(`Goals/LoweringSession.lean`) lifts the diagram to the Source session semantics
(`sourceLangEvents`) and the concrete intrinsic session semantics
(`IntrinsicSession.spec F`, every `F`): a lowered world built from the production
compilation of every fragment Source program, the program-to-body binding, the
environment map, a `G49Final.PassCorrect` with resource transport `D.fuel` and the
backward clause, and storage and event agreement through `D.globRel`. Blocked by
`intrinsicSessionSemantics` and `intrinsicStorageAccounting`: proved only once the
semantics it names is validated.

## Limitations (stated, not hidden)

* No raw-input-to-resolved-Source function exists at the base, so `Diagram.Total`
  asks, per fragment production run, for SOME resolved Source statement with the
  same production input (`Body.SameInput`: site, raw input, return slots, scope
  and state) that the diagram simulates; source context, environment and
  statement are existential. `SessionLift`'s binding fixes a Source program's
  compiled function bodies to its resolved body; the raw compilation stays
  existential per program (no resolver links raw syntax to Source declarations).
* The diagram's value and global relations are its own invariant, bound only by
  Boolean/integer reflection and total initial matching; storage and event
  agreement is `SessionLift`'s.
* Stated for the production fresh-name policy (`productionNames`), not the
  per-file `FreshNames.ofTable` instances of chain examples.
-/

namespace Solidity.Goals

open Solidity.Goal

/-- Production lowering on t0's fragment by one simulation diagram, under the
production fresh-name policy, lifted to the intrinsic session semantics
(option A). -/
@[goal Solidity.Correctness.Lowering.Sim.lowering_producer "ls3-lowering-compose" ←
    intrinsicSessionSemantics intrinsicStorageAccounting]
def loweringBySimulation : Prop :=
  letI : FreshNames := Shrink.Lowering.productionNames
  Shrink.Lowering.CallerBound ∧
    ∃ D : Shrink.Lowering.Diagram, D.Simulates ∧ D.Total ∧ Shrink.Lowering.SessionLift D

end Solidity.Goals
