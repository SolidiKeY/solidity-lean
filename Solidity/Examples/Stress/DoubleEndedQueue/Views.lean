import Solidity.Examples.Stress.DoubleEndedQueue.Wrap

/-!
# DoubleEndedQueue: the views

What `at` and `length` return is no clause of `spec!{ … }`, whose language has
no conversion between `int` and `uint` (`Gaps.lean`).  It is a formula: a
declared local computes the index in Solidity and is compared.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
open scoped Scoped

/-- `length()` is the distance from `_begin` to `_end` around the wrap: that many
steps after `_begin` is `_end`. -/
theorem length_exact : ⊢ dl!{
    (-170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727) →
      [ uint256 n = length(); int128 e; unchecked { e = _begin + int128(uint128(n)); }; ]
        e == _end } := by
  deque_prove

/-- `at(index)` is the slot `index` steps after `_begin`, around the wrap. -/
theorem at_exact : ⊢ dl!{
    [ bytes32 r = «at»(index); int128 k; unchecked { k = _begin + int128(uint128(index)); }; ]
      r == _data[k] } := by
  deque_prove

/-- `at(index)` reverts on an empty queue.  The general bound, `length() <= index`,
exceeds the default heartbeats and is not proved. -/
theorem at_empty : ⊢ dl!{
    _begin = _end → [ bytes32 r = «at»(index); ] false } := by
  deque_prove

end Solidity.Examples.Stress.DoubleEndedQueue
