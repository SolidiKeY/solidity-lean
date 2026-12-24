import Solidity.Examples.Stress.DoubleEndedQueue.Wrap

/-!
# DoubleEndedQueue: when a push or a pop commits

`⟨ f(); ⟩ true` says that a run of `f();` commits.  With `Reverts.lean` and
`Full.lean` these are exact conditions for calls without funds and indices in
the `int128` range.  Such a formula also needs each word the
call reads to be there (`0 <= owner`, `0 <= _data[_end]`), which every storage
of the contract has: a formula ranges over all storages.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
open scoped Scoped

/-- `pushBack(value);` commits for the owner of a queue that is not full. -/
theorem pushBack_commits : ⊢ dl!{
    (0 <= owner ∧ -170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧
      msg.value = 0 ∧ msg.sender = owner ∧ 0 <= _data[_end] ∧ ¬ _begin = _end + 1 ∧
      (_end = 170141183460469231731687303715884105727 →
        ¬ _begin = -170141183460469231731687303715884105728)) → ⟨ pushBack(v); ⟩ true } := by
  deque_prove

/-- `pushFront(value);` commits for the owner of a queue that is not full. -/
theorem pushFront_commits : ⊢ dl!{
    (0 <= owner ∧ -170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧
      msg.value = 0 ∧ msg.sender = owner ∧ ¬ _begin = _end + 1 ∧
      (_begin = -170141183460469231731687303715884105728 →
        ¬ _end = 170141183460469231731687303715884105727)) → ⟨ pushFront(v); ⟩ true } := by
  deque_prove

/-- `popBack();` commits for the owner of a queue that is not empty. -/
theorem popBack_commits : ⊢ dl!{
    (0 <= owner ∧ -170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧
      msg.value = 0 ∧ msg.sender = owner ∧ ¬ _begin = _end) →
      ⟨ bytes32 r = popBack(); ⟩ true } := by
  deque_prove

/-- `popFront();` commits for the owner of a queue that is not empty. -/
theorem popFront_commits : ⊢ dl!{
    (0 <= owner ∧ -170141183460469231731687303715884105728 <= _begin ∧
      _begin <= 170141183460469231731687303715884105727 ∧
      -170141183460469231731687303715884105728 <= _end ∧
      _end <= 170141183460469231731687303715884105727 ∧
      msg.value = 0 ∧ msg.sender = owner ∧ 0 <= _data[_begin] ∧ ¬ _begin = _end) →
      ⟨ bytes32 r = popFront(); ⟩ true } := by
  deque_prove

end Solidity.Examples.Stress.DoubleEndedQueue
