import Solidity.Examples.Stress.DoubleEndedQueue.Wrap

/-!
# DoubleEndedQueue: the pushes meet their clauses

The clauses are the NatSpec lines of `DoubleEndedQueue.sol`.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
local instance : InContract := ⟨DoubleEndedQueue⟩
open scoped Scoped

/-- `pushBack(value)`: the owner stores `value` at the old `_end`, which advances by one,
wrapping at `type(int128).max`; nothing else changes and the queue is not empty after. -/
theorem spec_pushBack : ⊢ spec!{ pushBack } := by deque_prove
/-- `pushFront(value)`: the owner moves `_begin` back by one, wrapping at
`type(int128).min`, and stores `value` there; nothing else changes. -/
theorem spec_pushFront : ⊢ spec!{ pushFront } := by deque_prove

end Solidity.Examples.Stress.DoubleEndedQueue
