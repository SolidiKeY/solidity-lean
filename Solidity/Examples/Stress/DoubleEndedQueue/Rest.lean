import Solidity.Examples.Stress.DoubleEndedQueue.Wrap

/-!
# DoubleEndedQueue: the other functions meet their clauses

The clauses are the NatSpec lines of `DoubleEndedQueue.sol`.  `at` is a
keyword of Lean, so its obligation is spelled `spec!{ «at» }`.
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue
local instance : InContract := ⟨DoubleEndedQueue⟩
open scoped Scoped

/-- `constructor(initialOwner)`: sets the owner, which is not zero, of an empty queue. -/
theorem spec_constructor : ⊢ spec!{ constructor } := by sol_prove
/-- `transferOwnership(newOwner)`: only the owner, only to a nonzero address, only `owner`. -/
theorem spec_transferOwnership : ⊢ spec!{ transferOwnership } := by sol_prove
/-- `clear()`: the owner sets both indices to zero; the slots are kept. -/
theorem spec_clear : ⊢ spec!{ clear } := by sol_prove
/-- `front()`: the slot at `_begin` of a nonempty queue; changes nothing. -/
theorem spec_front : ⊢ spec!{ front } := by sol_prove
/-- `empty()`: whether the indices are equal; changes nothing. -/
theorem spec_empty : ⊢ spec!{ empty } := by sol_prove
/-- `back()`: the slot before `_end`, across the wrap; changes nothing. -/
theorem spec_back : ⊢ spec!{ back } := by deque_prove
/-- `length()`: zero exactly if the queue is empty; changes nothing. -/
theorem spec_length : ⊢ spec!{ length } := by deque_prove
/-- `at(index)`: changes nothing.  Its result is no clause: see `Views.lean`. -/
theorem spec_at : ⊢ spec!{ «at» } := by deque_prove

end Solidity.Examples.Stress.DoubleEndedQueue
