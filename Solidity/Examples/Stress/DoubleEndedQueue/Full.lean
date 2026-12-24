import Solidity.Examples.Stress.DoubleEndedQueue.Wrap

/-!
# DoubleEndedQueue: a push on a full queue reverts

The queue is full where one index more would make the two meet: at
`_begin = _end + 1`, or across the wrap at `_end = 2^127 - 1`,
`_begin = -2^127`.  It holds `2^128 - 1` items then.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
open scoped Scoped

/-- `pushBack(value);` reverts on a full queue. -/
theorem pushBack_full : ⊢ dl!{
    (-170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧ _begin = _end + 1) →
      [ pushBack(v); ] false } := by
  deque_prove

/-- `pushBack(value);` reverts on a full queue whose indices are the ends of the range. -/
theorem pushBack_full_wrapped : ⊢ dl!{
    (_begin = -170141183460469231731687303715884105728 ∧
      _end = 170141183460469231731687303715884105727) → [ pushBack(v); ] false } := by
  deque_prove

/-- `pushFront(value);` reverts on a full queue. -/
theorem pushFront_full : ⊢ dl!{
    (-170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧ _begin = _end + 1) →
      [ pushFront(v); ] false } := by
  deque_prove

/-- `pushFront(value);` reverts on a full queue whose indices are the ends of the range. -/
theorem pushFront_full_wrapped : ⊢ dl!{
    (_begin = -170141183460469231731687303715884105728 ∧
      _end = 170141183460469231731687303715884105727) → [ pushFront(v); ] false } := by
  deque_prove

end Solidity.Examples.Stress.DoubleEndedQueue
