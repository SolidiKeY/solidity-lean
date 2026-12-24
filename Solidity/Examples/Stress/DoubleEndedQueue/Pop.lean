import Solidity.Examples.Stress.DoubleEndedQueue.Wrap

/-!
# DoubleEndedQueue: the pops meet their clauses

The clauses are the NatSpec lines of `DoubleEndedQueue.sol`.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
local instance : InContract := ⟨DoubleEndedQueue⟩
open scoped Scoped

/-- `popBack()`: the owner takes the slot before the old `_end` (across the wrap),
which is cleared and becomes `_end`; nothing else changes. -/
theorem spec_popBack : ⊢ spec!{ popBack } := by deque_prove
/-- `popFront()`: the owner takes the slot at the old `_begin`, which is cleared, and
`_begin` advances by one, wrapping; nothing else changes. -/
theorem spec_popFront : ⊢ spec!{ popFront } := by deque_prove

end Solidity.Examples.Stress.DoubleEndedQueue
