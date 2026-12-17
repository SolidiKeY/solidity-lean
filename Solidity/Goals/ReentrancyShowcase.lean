import Solidity.Tools.Goal
import Solidity.Examples.Reentrancy.Position

namespace Solidity.Goals

open Solidity.Goal
open Solidity.Examples.Reentrancy.Position

/-! The plan goal `reentrancyShowcase` (`rx1-reentrancy-showcase`) has its own module. A lending position is transiently
unhealthy during an untrusted callback from `take()`; `liquidate()` is another entrypoint
(`Examples/Reentrancy/Position.lean`, Verity's `ReentrancyRelyGuarantee` scenario at `c8e9371c`).

Without a lock, `NoLock.takeF` (healthy and not liquidated before `take()`, healthy again after it, implies not
liquidated) fails under the any-caller model (`ValidM .any`, which allows a callee to leave any state) and under callers
restricted to the contract's own entries (`nonReentrant NoLock.entries`).

The counterexample tool (`Tools/Counterexample.lean`) refutes `NoLock.replayF` at a start state `σ` with kernel
certificate `Fml.eval3Peel … = .ff`. `NoLock.replayF` replaces the callback with an inline re-entrant `liquidate()`;
`NoLock.takeF` fails at the same `σ` with that callback. The claim that `replayF` is `takeF` so inlined is by
inspection, not a theorem.

With a lock, `take()` keeps `healthy || locked` (`Locked.inv`) against every callee that keeps it (`ValidM .any`); this
invariant is owed at the callback, where the lock makes it hold. Both entries keep it under the entries' callbacks
(under it `liquidate()` reverts). Both entries revert while locked (`Reentry.Guards`), so `ReachAny` calls into entries
are the identity. `Locked.noLiquidationF` holds during `take()` against re-entrant callers without assuming an
invariant; under `any` a callee does liquidate (`noLiquidation_not_any` in the checks). -/
@[goal Solidity.Examples.Goals.ReentrancyShowcase.reentrancy_showcase "rx1-reentrancy-showcase"]
def reentrancyShowcase : Prop :=
  (∃ σ : State NoLock [],
      Fml.eval3Peel (Tools.poolDom []) [] σ NoLock.replayF = .ff ∧
      ¬ holdsR (.nonReentrant NoLock.entries) Invariant.top.fml true σ NoLock.takeF) ∧
  ¬ ValidM (.nonReentrant NoLock.entries) (.withCallback .top) NoLock.takeF ∧
  ¬ ValidM .any (.withCallback .top) NoLock.takeF ∧
  ValidM .any (.withCallback Locked.inv) Locked.takeKeepsF ∧
  ValidM (.nonReentrant Locked.entries) (.withCallback Locked.inv) Locked.takeKeepsF ∧
  ValidM (.nonReentrant Locked.entries) (.withCallback Locked.inv) Locked.liquidateKeepsF ∧
  (∀ J : StateInv Locked, Locked.entries.Guards J) ∧
  (∀ (J : StateInv Locked) (g g' : State Locked []), Locked.entries.held g.storage →
      Locked.entries.ReachAny J g g' → g' = g) ∧
  ValidM (.nonReentrant Locked.entries) (.withCallback .top) Locked.noLiquidationF

end Solidity.Goals
