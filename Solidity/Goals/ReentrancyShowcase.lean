import Solidity.Tools.Goal
import Solidity.Examples.Reentrancy.Position

/-! The plan goal `reentrancyShowcase` (`rx1-reentrancy-showcase`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal
open Solidity.Examples.Reentrancy.Position

/-! A lending position whose `take()` is transiently unhealthy while it calls an
untrusted callback, and whose `liquidate()` is a second entrypoint
(`Examples/Reentrancy/Position.lean`, the scenario of Verity's
`Contracts/ReentrancyRelyGuarantee/Contract.lean` at `c8e9371c`).

1. **No lock** (`NoLock`): "a position healthy and not liquidated before
   `take()`, and healthy after it, is not liquidated" (`NoLock.takeF`) is false
   under the any-caller model (`ValidM .any`, a callee leaving any state),
   and already when the callee may only call the contract's own entries
   (`nonReentrant NoLock.entries`).  The counterexample is replayable: at one
   start state `σ` the counterexample tool's certificate refutes the formula
   with the callback replaced by a re-entrant `liquidate()` inlined
   (`Fml.eval3Peel … = .ff`, `NoLock.replayF`, `Tools/Counterexample.lean`),
   and `NoLock.takeF` fails at the same `σ` under the entries' callbacks.
2. **With a lock** (`Locked`): `healthy || locked` (`Locked.inv`) is kept by
   `take()` against every callee that keeps it (`ValidM .any`), and by both
   entries under the entries' callbacks (`nonReentrant Locked.entries`), so
   every re-entrant caller keeps it; both entries revert while the lock is
   held (`Reentry.Guards`), so while `take()` holds it a callee calling back
   into any entries, any number of times, changes nothing (`ReachAny` is the
   identity), and no liquidation happens during `take()`
   (`Locked.noLiquidationF`, with no invariant assumed). -/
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
  -- the lock turns every re-entrant call away while `take()` holds it
  (∀ J : StateInv Locked, Locked.entries.Guards J) ∧
  (∀ (J : StateInv Locked) (g g' : State Locked []), Locked.entries.held g.storage →
      Locked.entries.ReachAny J g g' → g' = g) ∧
  -- no liquidation during `take()`
  ValidM (.nonReentrant Locked.entries) (.withCallback .top) Locked.noLiquidationF

end Solidity.Goals
