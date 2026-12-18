import Solidity.Goals.ReentrancyShowcase
import Solidity.Examples.Reentrancy.NoLock
import Solidity.Examples.Reentrancy.Locked

/-! Proof and controls for the plan goal `reentrancyShowcase`. -/

namespace Solidity.Examples.Goals.ReentrancyShowcase

open Solidity.Examples.Reentrancy

/-- **The showcase**: without a lock, the claim "healthy before and after
`take()`, never liquidated" is refuted by a replayable counterexample; with a
lock, `healthy || locked` is kept by every re-entrant caller, which the lock
turns away during `take()`, and no liquidation happens. -/
theorem reentrancy_showcase : Solidity.Goals.reentrancyShowcase :=
  ⟨⟨NoLock.start, NoLock.replay_certified, NoLock.takeF_fails⟩,
    NoLock.takeF_not_nonReentrant, NoLock.takeF_not_any,
    Locked.takeKeeps_any, Locked.takeKeeps, Locked.liquidateKeeps,
    Locked.guards, fun J _ _ hh h => Locked.reachAny_eq J hh h, Locked.noLiquidation⟩

/--
info: proved Solidity.Goals.reentrancyShowcase ← Solidity.Examples.Goals.ReentrancyShowcase.reentrancy_showcase plan rx1-reentrancy-showcase
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.reentrancyShowcase

/--
info: 'Solidity.Examples.Goals.ReentrancyShowcase.reentrancy_showcase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reentrancy_showcase

/-! The lock's claims are not vacuous: no liquidation during `take()` is
what the lock gives against re-entrant callers, not against a callee that may
leave any state, which liquidates while the lock is held. -/

/-- `Locked`'s storage: `healthy`, `locked`, `liquidated`. -/
def lockedSt (h l q : Bool) : Storage Position.Locked :=
  .cons (.prim h) (.cons (.prim l) (.cons (.prim q) .nil))

/-- A healthy, unlocked, not liquidated position. -/
def lockedStart : State Position.Locked [] :=
  { storage := lockedSt true false false, H := [], heap := Heap.empty, env := () }

/-- **Control**: under the any-caller model, a callee liquidates during
`take()` despite the lock. -/
theorem noLiquidation_not_any :
    ¬ ValidM .any (.withCallback .top) Position.Locked.noLiquidationF := by
  intro h
  have H := h lockedStart rfl _
    (.cons (NoLock.execOfRun (o := ⟨lockedStart, List.prefix_refl _⟩) rfl rfl)
      (.cons (NoLock.execOfRun rfl rfl)
        (.cons (NoLock.execOfRun rfl rfl)
          (.cons (ExecSM.transferResume (st := lockedSt false true true) (nt := [])
              (sb := lockedStart.selfBalance) rfl rfl trivial trivial trivial)
            (.cons (NoLock.execOfRun rfl rfl) (.cons (NoLock.execOfRun rfl rfl) .nil))))))
  have replayPost := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at replayPost
  exact absurd replayPost (by with_unfolding_all decide)

end Solidity.Examples.Goals.ReentrancyShowcase
