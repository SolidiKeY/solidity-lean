import Solidity.Examples.GhostState.History
import Solidity.Calculus.GhostState.Goal

/-!
Checks for the plan goal `ghostErasure`: the pin, its axioms, and that the
ghost code it erases does something.
-/

namespace Solidity.Examples.Goals.GhostErasure

open Solidity.GhostState Solidity.Examples.GhostState.History

example : Solidity.Goals.ghostErasure := ghost_erasure

-- On one line: the heartbeat ratchet files a guarded command under its own line, and
-- `proved` makes this one walk the proof's axioms, which `open` did not.
/--
info: proved Solidity.Goals.ghostErasure ← Solidity.GhostState.ghost_erasure plan dv5-ghost-state
-/
#guard_msgs in #roadmap_goal Solidity.Goals.ghostErasure

/--
info: 'Solidity.GhostState.ghost_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ghost_erasure

/-- info: 'Solidity.GhostState.GhostTaclet.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GhostTaclet.sound

/--
info: 'Solidity.Examples.GhostState.History.never_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms never_paid

/-! ## Ghost code runs

A ghost assignment that reads the parameter leaves its value in the ghost
state: the equation of the goal forgets something. -/

/-- `deposit(3)` from deployment. -/
private def three : State MatchedVault [.val .uint] :=
  (State.init MatchedVault).push (t := .val .uint) ⟨3, rfl⟩

/-- `deposit(2 ** 255)` from `total == 0`: its second addition overflows. -/
private def tooMuch : State MatchedVault [.val .uint] :=
  (State.init MatchedVault).push (t := .val .uint) ⟨2 ^ 255, by decide +kernel⟩

private def historyAfter (σ : State MatchedVault [.val .uint]) : Option (List Int) :=
  (deposit.run σ ⟨([10], ()), ()⟩).toOption.map fun o => o.2.fields.1

-- The history grows by the amount, on top of what it held.
#guard historyAfter three = some [10, 3]
-- A run that reverts keeps no ghost state.
#guard historyAfter tooMuch = none
#guard (Prog.run tooMuch plainDeposit).toOption.isNone

/-! ## Erasure as a rule -/

/-- `{history := []} ⟨[ deposit(v); ]⟩ !paid`: the ghost code is erased, then the update. -/
example (m : Modality) : GhostSteps (Δ := [])
    dl{ ghostUpd history := .empty ; dl{ ghostRun[m] deposit ; dl{ ghostFree notPaid } } }
    dl{ ghostFree Solidity.GhostState.specModal m plainDeposit notPaid } :=
  .trans (.upd _ _ (.rule (.ghostErasure ..))) (.rule (.ghostUpdateDrop ..))

end Solidity.Examples.Goals.GhostErasure
