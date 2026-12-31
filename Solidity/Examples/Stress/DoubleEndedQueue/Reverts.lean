import Solidity.Examples.Stress.DoubleEndedQueue.Wrap

/-!
# DoubleEndedQueue: when a call reverts

An obligation of `spec!{ … }` is a box, which a reverting run meets, so the
revert conditions are formulas of their own: `[ f(); ] false` says that no run
of `f();` commits.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
open scoped Scoped

/-- `transferOwnership(w);` reverts for a sender that is not the owner. -/
theorem transferOwnership_onlyOwner : ⊢ dl!{
    ¬ msg.sender = owner → [ transferOwnership(w); ] false } := by
  sol_prove

/-- `pushBack(v);` reverts for a sender that is not the owner. -/
theorem pushBack_onlyOwner : ⊢ dl!{
    ¬ msg.sender = owner → [ pushBack(v); ] false } := by
  sol_prove

/-- `pushFront(v);` reverts for a sender that is not the owner. -/
theorem pushFront_onlyOwner : ⊢ dl!{
    ¬ msg.sender = owner → [ pushFront(v); ] false } := by
  sol_prove

/-- `popBack();` reverts for a sender that is not the owner. -/
theorem popBack_onlyOwner : ⊢ dl!{
    ¬ msg.sender = owner → [ popBack(); ] false } := by
  sol_prove

/-- `popFront();` reverts for a sender that is not the owner. -/
theorem popFront_onlyOwner : ⊢ dl!{
    ¬ msg.sender = owner → [ popFront(); ] false } := by
  sol_prove

/-- `clear();` reverts for a sender that is not the owner. -/
theorem clear_onlyOwner : ⊢ dl!{
    ¬ msg.sender = owner → [ clear(); ] false } := by
  sol_prove

/-- `constructor(address(0));` reverts. -/
theorem constructor_zero : ⊢ dl!{
    [ constructor(0); ] false } := by
  sol_prove

/-- `transferOwnership(address(0));` reverts. -/
theorem transferOwnership_zero : ⊢ dl!{
    [ transferOwnership(0); ] false } := by
  sol_prove

/-- `popBack();` reverts on an empty queue. -/
theorem popBack_empty : ⊢ dl!{
    _begin = _end → [ popBack(); ] false } := by
  sol_prove

/-- `popFront();` reverts on an empty queue. -/
theorem popFront_empty : ⊢ dl!{
    _begin = _end → [ popFront(); ] false } := by
  sol_prove

/-- `front();` reverts on an empty queue. -/
theorem front_empty : ⊢ dl!{
    _begin = _end → [ bytes32 r = front(); ] false } := by
  sol_prove

/-- `back();` reverts on an empty queue. -/
theorem back_empty : ⊢ dl!{
    _begin = _end → [ bytes32 r = back(); ] false } := by
  sol_prove

end Solidity.Examples.Stress.DoubleEndedQueue
