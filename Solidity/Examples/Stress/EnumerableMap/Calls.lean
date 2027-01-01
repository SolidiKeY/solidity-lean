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

theorem remove_absent_commits :
    ⊢ dl!{ msg.sender == owner → _index[k] == 0 → ⟨ bool r = remove(k); ⟩ r == false } := by
  sol_prove

theorem tryGet_present_commits :
    ⊢ dl!{ _index[k] != 0 → ⟨ (bool p, uint256 r) = tryGet(k); ⟩ p == true && r == _values[k] } := by
  sol_prove

theorem tryGet_missing_commits :
    ⊢ dl!{ _index[k] == 0 → ⟨ (bool p, uint256 r) = tryGet(k); ⟩ p == false && r == _values[k] } := by
  sol_prove

namespace ArrayReadLimit

def ArrayReader : Contract := contract!{
  address[] ks;
  function readAt(uint256 i) external view returns (address) {
    if (i >= ks.length) { revert(); }
    return ks[i];
  }
}
local instance : InContract := ⟨ArrayReader⟩

-- Keep the guard and one storage read from `at`, with a single value result.
/--
error: unsolved goals
case leaf1
⊢ dl{ ∀ uint i, i < ks.length, { a := 0 }, { se1 := i }, { se2 := 0 }, { se4 := ks.length }, { se3 := se1 >= se4 },
    se3 = true ⟹ false }

case leaf2
⊢ dl{ ∀ uint i, i < ks.length, { a := 0 }, { se1 := i }, { se2 := 0 }, { se4 := ks.length }, { se3 := se1 >= se4 },
    se3 = false, { se2 := find(storage, ks[se1]) }, { a := se2 } ⟹ a = find(storage, ks[i]) }
-/
#guard_msgs in
example : ⊢ dl!{ i < ks.length → ⟨ address a = readAt(i); ⟩ a == ks[i] } := by
  sol_prove

end ArrayReadLimit

end Solidity.Examples.Stress.EnumerableMap.Calls
