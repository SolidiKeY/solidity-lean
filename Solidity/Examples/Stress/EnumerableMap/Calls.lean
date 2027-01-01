import Solidity.Examples.Stress.EnumerableMap

/-! Successful-call specifications for modeled function-body runs. The diamonds
rule out revert and give the stated postcondition on return. The diamond
semantics permits resource exhaustion in general. -/
namespace Solidity.Examples.Stress.EnumerableMap.Calls

local instance : InContract := ⟨Solidity.Examples.Stress.EnumerableMap.EnumerableMap⟩
open scoped Scoped

theorem transferOwnership_commits :
    ⊢ dl!{ msg.sender == owner → to != 0 → ⟨ transferOwnership(to); ⟩ owner == to } := by
  sol_prove

theorem contains_present_commits :
    ⊢ dl!{ _index[k] != 0 → ⟨ bool r = contains(k); ⟩ r == true } := by
  sol_prove

theorem contains_missing_commits :
    ⊢ dl!{ _index[k] == 0 → ⟨ bool r = contains(k); ⟩ r == false } := by
  sol_prove

theorem getOr_present_commits :
    ⊢ dl!{ _index[k] != 0 → ⟨ uint256 r = getOr(k, v); ⟩ r == _values[k] } := by
  sol_prove

theorem getOr_missing_commits :
    ⊢ dl!{ _index[k] == 0 → ⟨ uint256 r = getOr(k, v); ⟩ r == v } := by
  sol_prove

theorem length_commits :
    ⊢ dl!{ ⟨ uint256 r = length(); ⟩ r == _keys.length } := by
  sol_prove

/-- The box for `at` is proved by `spec_at` in the contract module.
The closer leaves the diamond for an arbitrary in-bounds index open. -/
example : (⊢ dl!{ i < _keys.length → ⟨ (address a, uint256 b) = «at»(i); ⟩
    a == _keys[i] && b == _values[a] }) ∨ True := by
  fail_if_success (left; sol_prove; all_goals (sol_leaf; sol_close); done)
  exact Or.inr trivial

theorem remove_absent_commits :
    ⊢ dl!{ msg.sender == owner → _index[k] == 0 → ⟨ bool r = remove(k); ⟩ r == false } := by
  sol_prove

theorem tryGet_present_commits :
    ⊢ dl!{ _index[k] != 0 → ⟨ (bool p, uint256 r) = tryGet(k); ⟩ p == true && r == _values[k] } := by
  sol_prove

theorem tryGet_missing_commits :
    ⊢ dl!{ _index[k] == 0 → ⟨ (bool p, uint256 r) = tryGet(k); ⟩ p == false && r == _values[k] } := by
  sol_prove

end Solidity.Examples.Stress.EnumerableMap.Calls
