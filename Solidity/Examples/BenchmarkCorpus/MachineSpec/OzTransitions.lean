import Solidity.Examples.Benchmark.SolkeyOz.OZPausable
import Solidity.Examples.Benchmark.SolkeyOz.OZReentrancyGuard
import Solidity.Examples.Benchmark.SolkeyOz.OZOwnable2Step

/-!
# The OpenZeppelin ports: the transition and frame facts their specs leave out

`{ old := storage }` is the entry snapshot and `{ storage := old } φ` reads `φ`
in it (`\old(φ)`).  A box speaks of successful runs only, and none of these
functions pays or calls out, so no callback premise arises.  "cited" is the
port's own theorem, under its `spec!` premises (`msg.value == 0`, typed
parameters and storage; a constructor from the empty storage); the others are
proved here without them.

`OZPausable`, `_paused` (a `bool`):

| function | transition | by |
|---|---|---|
| `constructor` | ends in `false` | cited `spec_constructor` |
| `pause` | `false -> true` | cited `spec_pause` |
| `unpause` | `true -> false` | cited `spec_unpause` |
| `normalProcess` | `false -> false` | cited `spec_normalProcess` |
| `drasticMeasure` | `true -> true` | cited `spec_drasticMeasure` |
| `paused` | unchanged | `paused_keeps_paused` |

`OZReentrancyGuard`, `_status` (a `uint256` that takes the values of the
constants `NOT_ENTERED = 1` and `ENTERED = 2`, not an enum).  The port's specs
assume the invariant `_status == 1` and prove it kept; from any entry state:

| function | transition | by |
|---|---|---|
| `constructor` | ends in `NOT_ENTERED` | cited `spec_constructor` |
| `callback`, `countLocalRecursive`, `guardedCheckEntered` | any but `ENTERED` `-> NOT_ENTERED` | `*_transition` |
| `unguardedCheckNotEntered` | any but `ENTERED`, unchanged | `unguardedCheckNotEntered_transition` |

The `nonReentrant` guard tests `_status == ENTERED`, so the source is any
value but `ENTERED`; it is `NOT_ENTERED` under the port's invariant only.

`OZOwnable2Step`, `_owner` and `_pendingOwner` (`address`es):

| function | `_owner` | `_pendingOwner` | by |
|---|---|---|---|
| `constructor` | ends in `initialOwner` | ends in `0` | cited `spec_constructor` |
| `renounceOwnership` | `msg.sender -> 0` | ends in `0` | cited `spec_renounceOwnership` |
| `transferOwnership` | `msg.sender`, unchanged | ends in `newOwner` | cited `spec_transferOwnership` |
| `acceptOwnership` | ends in `msg.sender` | `msg.sender -> 0` | cited `spec_acceptOwnership` |
| `owner` | unchanged, cited `spec_owner` | unchanged | `owner_keeps_pendingOwner` |
| `pendingOwner` | unchanged | unchanged, cited `spec_pendingOwner` | `pendingOwner_keeps_owner` |
-/

namespace Solidity.Examples.Benchmark.MachineSpec.OzTransitions

open scoped Scoped

section Pausable
open SolkeyOz.OZPausable
local instance : InContract := ⟨OZPausable⟩

/-- `paused()` leaves `_paused` unchanged (its spec, `p == _paused`, does not
say so). -/
theorem paused_keeps_paused :
    ⊢ dl!{ { old := storage } [ bool p = paused(); ]
      find(storage, _paused) = find(old, _paused) } := by sol_prove
end Pausable

section ReentrancyGuard
open SolkeyOz.OZReentrancyGuard
local instance : InContract := ⟨OZReentrancyGuard⟩

/-- `callback()` starts unlocked and ends in `NOT_ENTERED`. -/
theorem callback_transition :
    ⊢ dl!{ { old := storage } [ callback(); ]
      ({ storage := old } _status != ENTERED ∧ _status == NOT_ENTERED) } := by sol_prove

/-- `countLocalRecursive(n)` starts unlocked and ends in `NOT_ENTERED`, for
every `n`. -/
theorem countLocalRecursive_transition :
    ⊢ dl!{ { old := storage } [ countLocalRecursive(n); ]
      ({ storage := old } _status != ENTERED ∧ _status == NOT_ENTERED) } := by sol_prove

/-- `guardedCheckEntered()` starts unlocked and ends in `NOT_ENTERED`. -/
theorem guardedCheckEntered_transition :
    ⊢ dl!{ { old := storage } [ guardedCheckEntered(); ]
      ({ storage := old } _status != ENTERED ∧ _status == NOT_ENTERED) } := by sol_prove

/-- `unguardedCheckNotEntered()` starts unlocked and leaves `_status`
unchanged. -/
theorem unguardedCheckNotEntered_transition :
    ⊢ dl!{ { old := storage } [ unguardedCheckNotEntered(); ]
      ({ storage := old } _status != ENTERED ∧
        find(storage, _status) = find(old, _status)) } := by sol_prove
end ReentrancyGuard

section Ownable2Step
open SolkeyOz.OZOwnable2Step
local instance : InContract := ⟨OZOwnable2Step⟩

/-- `owner()` leaves `_pendingOwner` unchanged. -/
theorem owner_keeps_pendingOwner :
    ⊢ dl!{ { old := storage } [ address o = owner(); ]
      find(storage, _pendingOwner) = find(old, _pendingOwner) } := by sol_prove

/-- `pendingOwner()` leaves `_owner` unchanged. -/
theorem pendingOwner_keeps_owner :
    ⊢ dl!{ { old := storage } [ address p = pendingOwner(); ]
      find(storage, _owner) = find(old, _owner) } := by sol_prove
end Ownable2Step

/-- Every fact above, for one axiom pin. -/
def facts := And.intro paused_keeps_paused <| And.intro callback_transition <|
  And.intro countLocalRecursive_transition <| And.intro guardedCheckEntered_transition <|
  And.intro unguardedCheckNotEntered_transition <|
  And.intro owner_keeps_pendingOwner pendingOwner_keeps_owner

/--
info: 'Solidity.Examples.Benchmark.MachineSpec.OzTransitions.facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms facts

end Solidity.Examples.Benchmark.MachineSpec.OzTransitions
