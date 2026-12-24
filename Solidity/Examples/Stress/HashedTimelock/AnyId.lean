import Solidity.Calculus.Closers
import Solidity.Calculus.SurfaceSpec
import Solidity.Frontend.Testing

/-!
# `open` at any id: a changed contract

`AnyId.sol` is `HashedTimelock.sol` with two lines of `open` changed: the id is
a fourth argument `anyId` in place of the `keccak256(abi.encode(..))` of the
swap's terms, whose 192 byte writes no closer gets past. The facts hold for
every `anyId`, so for the hash too, but that step is not proved: they are
theorems about `HashedTimelockAnyId`, not about `HashedTimelock`.
-/

solc_import "AnyId.ast.json" hash 0x044b56f2ae13e6bc
  as Solidity.Examples.Stress.HashedTimelock.AnyId.HashedTimelockAnyId testing

namespace Solidity.Examples.Stress.HashedTimelock.AnyId

local instance : InContract := ⟨HashedTimelockAnyId⟩
open scoped Scoped

/-- **`open` takes a free id to `Open`**, whatever the id is. -/
theorem open_step : ⊨ᶠ dl!{ { old := storage } [ i = «open»(r, h, d, id); ]
    (find(old, swaps[id].status) = 0 ∧ find(storage, swaps[id].status) = 1 ∧ i = id) } := by
  sol_auto

/-- **It writes down the swap's terms.** -/
theorem open_terms : ⊨ᶠ dl!{ [ i = «open»(r, h, d, id); ]
    (swaps[id].sender == msg.sender ∧ swaps[id].recipient == r ∧ swaps[id].amount == msg.value ∧
      swaps[id].hashlock == h ∧ swaps[id].deadline == d) } := by
  sol_auto

/-- **No other swap changes its status.** -/
theorem open_frame : ⊨ᶠ dl!{ { old := storage } [ i = «open»(r, h, d, id); ]
    (∀ uint k; (¬ k = id → find(storage, swaps[k].status) = find(old, swaps[k].status))) } := by
  sol_auto

/-- **It is refused while paused**, without value and for the zero recipient. -/
theorem open_guards : ⊨ᶠ dl!{ { old := storage } [ i = «open»(r, h, d, id); ]
    (find(old, paused) = false ∧ 0 < msg.value ∧ ¬ r = 0) } := by
  sol_auto

/-- info: 'Solidity.Examples.Stress.HashedTimelock.AnyId.open_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_step
/-- info: 'Solidity.Examples.Stress.HashedTimelock.AnyId.open_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_frame
end Solidity.Examples.Stress.HashedTimelock.AnyId
