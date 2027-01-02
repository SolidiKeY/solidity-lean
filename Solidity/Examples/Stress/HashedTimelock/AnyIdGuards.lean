import Solidity.Examples.Stress.HashedTimelock.AnyId

/-!
# `open` at any id: the totals and the guards

For the changed contract of `AnyId.lean`: the totals, the guards, with `paused` read at
entry, and the deadline's bounds, for which the source has no clause.
-/

namespace Solidity.Examples.Stress.HashedTimelock.AnyIdGuards

open AnyId
local instance : InContract := ⟨HashedTimelockAnyId⟩
open scoped Scoped

/-- **The totals go up** by one swap and by its value. -/
theorem open_totals : ⊨ᶠ dl!{ { old := storage } [ i = «open»(r, h, d, id); ]
    (find(storage, openSwaps) = find(old, openSwaps) + 1 ∧
      find(storage, totalLocked) = find(old, totalLocked) + msg.value) } := by
  sol_auto

/-- **The deadline is an hour to thirty days ahead.** -/
theorem open_deadline : ⊨ᶠ dl!{ [ i = «open»(r, h, d, id); ]
    (¬ d < block.timestamp + 3600 ∧ ¬ d > block.timestamp + 2592000) } := by
  sol_auto

/-- **It is refused while paused**, without value and for the zero recipient. -/
theorem open_guards : ⊨ᶠ dl!{ { old := storage } [ i = «open»(r, h, d, id); ]
    (find(old, paused) = false ∧ 0 < msg.value ∧ ¬ r = 0) } := by
  sol_auto

end Solidity.Examples.Stress.HashedTimelock.AnyIdGuards
