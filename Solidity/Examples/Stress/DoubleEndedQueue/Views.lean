import Solidity.Examples.Stress.DoubleEndedQueue.Wrap

/-!
# DoubleEndedQueue: the views

The exact results of `at` and `length` are no clauses of `spec!{ … }`, whose language has
no conversion between `int` and `uint` (`Gaps.lean`).  They are formulas: a
declared local computes the index in Solidity and is compared.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
open scoped Scoped

/-- `length()` steps after `_begin`, around the wrap, is `_end`.  With `length_lt` this
fixes the result: the distance from `_begin` to `_end` modulo `2^128`. -/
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

/-- `length()` is below `2^128`. -/
theorem length_lt : ⊢ dl!{
    [ uint256 n = length(); ] n < 340282366920938463463374607431768211456 } := by
  deque_prove

/-- `at(0)` commits on a queue that is not empty.  Other indices are not proved. -/
theorem at_commits : ⊢ dl!{
    (-170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧
      msg.value = 0 ∧ 0 <= _data[_begin] ∧ ¬ _begin = _end) → ⟨ bytes32 r = «at»(0); ⟩ true } := by
  deque_prove

end Solidity.Examples.Stress.DoubleEndedQueue
