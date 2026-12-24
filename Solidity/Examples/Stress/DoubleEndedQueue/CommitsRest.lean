import Solidity.Examples.Stress.DoubleEndedQueue.Wrap

/-!
# DoubleEndedQueue: when the other calls commit

`⟨ f(); ⟩ true` says that a run of `f();` commits, as in `Commits.lean`;
for `at` see `Views.lean`.  No funds are sent.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
open scoped Scoped

/-- `front();` commits on a queue that is not empty. -/
theorem front_commits : ⊢ dl!{
    (-170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧
      msg.value = 0 ∧ 0 <= _data[_begin] ∧ ¬ _begin = _end) → ⟨ bytes32 r = front(); ⟩ true } := by
  sol_prove

/-- `back();` commits on a queue that is not empty. -/
theorem back_commits : ⊢ dl!{
    (-170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧
      msg.value = 0 ∧ ¬ _begin = _end) → ⟨ bytes32 r = back(); ⟩ true } := by
  deque_prove

/-- `length();` commits on any queue. -/
theorem length_commits : ⊢ dl!{
    (-170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧
      msg.value = 0) → ⟨ uint256 n = length(); ⟩ true } := by
  deque_prove

/-- `empty();` commits on any queue. -/
theorem empty_commits : ⊢ dl!{
    (-170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧
      msg.value = 0) → ⟨ bool b = empty(); ⟩ true } := by
  sol_prove

/-- `clear();` commits for the owner. -/
theorem clear_commits : ⊢ dl!{
    (0 <= owner ∧ -170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧
      msg.value = 0 ∧ msg.sender = owner) → ⟨ clear(); ⟩ true } := by
  sol_prove

/-- `transferOwnership(newOwner);` commits for the owner and a nonzero address. -/
theorem transferOwnership_commits : ⊢ dl!{
    (0 <= owner ∧ msg.value = 0 ∧ msg.sender = owner ∧ 0 <= w ∧ ¬ w = 0) →
      ⟨ transferOwnership(w); ⟩ true } := by
  sol_prove

/-- `constructor(initialOwner);` commits for a nonzero address. -/
theorem constructor_commits : ⊢ dl!{
    (msg.value = 0 ∧ 0 <= w ∧ ¬ w = 0) → ⟨ constructor(w); ⟩ true } := by
  sol_prove

end Solidity.Examples.Stress.DoubleEndedQueue
