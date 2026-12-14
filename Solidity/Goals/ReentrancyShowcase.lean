import Solidity.Tools.Goal
import Solidity.Examples.Reentrancy.Position

/-! The plan goal `reentrancyShowcase` (`rx1-reentrancy-showcase`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal
open Solidity.Examples.Reentrancy.Position

/-! A lending position whose `take()` is transiently unhealthy while it calls an
untrusted callback, and whose `liquidate()` is a second entrypoint
(`Examples/Reentrancy/Position.lean`, the scenario of Verity's
`ReentrancyRelyGuarantee` example at `c8e9371c`).

1. **No lock** (`NoLock`): "a position healthy and not liquidated before
   `take()`, and healthy after it, is not liquidated" (`NoLock.takeF`) is false
   under the any-caller model (`ValidM .any`, a callee leaving any state),
   and already when the callee may only call the contract's own entries
   (`nonReentrant NoLock.entries`).  The counterexample is replayable: the
   counterexample tool (`Tools/Counterexample.lean`) refutes `NoLock.replayF`,
   the claim with the callback replaced by one re-entrant `liquidate()`
   written inline, at a start state `σ` (its kernel certificate,
   `Fml.eval3Peel … = .ff`), and `NoLock.takeF` fails at the same `σ` with the
   callee calling back into `liquidate()`.  That `replayF` is `takeF` so
   inlined is by inspection, not a theorem.
2. **With a lock** (`Locked`): `healthy || locked` (`Locked.inv`) is kept by
   `take()` against every callee that keeps it (`ValidM .any`; owed where
   control leaves for the callback, which the lock makes hold), and by both
   entries under the entries' callbacks (under it `liquidate()` reverts).
   Both entries revert while the lock is held (`Reentry.Guards`), so then
   calls back into any entries change nothing (`ReachAny` is the identity),
   and no liquidation happens during `take()` against re-entrant callers
   (`Locked.noLiquidationF`, no invariant assumed; under `any` a callee does
   liquidate, `noLiquidation_not_any` in the checks). -/
@[goal Solidity.Examples.Goals.ReentrancyShowcase.reentrancy_showcase "rx1-reentrancy-showcase"]
def reentrancyShowcase : Prop :=
  -- (1) no lock: refuted, with a replayable counterexample
  (∃ σ : State NoLock [],
      Fml.eval3Peel (Tools.poolDom []) [] σ NoLock.replayF = .ff ∧
      ¬ holdsR (.nonReentrant NoLock.entries) Invariant.top.fml true σ NoLock.takeF) ∧
  ¬ ValidM (.nonReentrant NoLock.entries) (.withCallback .top) NoLock.takeF ∧
  ¬ ValidM .any (.withCallback .top) NoLock.takeF ∧
  -- (2) with a lock: `healthy || locked` kept by every re-entrant caller
  ValidM .any (.withCallback Locked.inv) Locked.takeKeepsF ∧
  ValidM (.nonReentrant Locked.entries) (.withCallback Locked.inv) Locked.takeKeepsF ∧
  ValidM (.nonReentrant Locked.entries) (.withCallback Locked.inv) Locked.liquidateKeepsF ∧
  (∀ J : StateInv Locked, Locked.entries.Guards J) ∧
  (∀ (J : StateInv Locked) (g g' : State Locked []), Locked.entries.held g.storage →
      Locked.entries.ReachAny J g g' → g' = g) ∧
  ValidM (.nonReentrant Locked.entries) (.withCallback .top) Locked.noLiquidationF

end Solidity.Goals
