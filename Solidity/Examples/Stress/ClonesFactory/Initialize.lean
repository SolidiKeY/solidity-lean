import Solidity.Examples.Stress.ClonesFactory.Source

/-!
# Stress test, ClonesFactory: `cloneAndInitialize` and `cloneBatch`

Proved of `ClonesFactoryCreated`, clause by clause, as in `Deterministic.lean`. The initialization call
carries no data here. Of `cloneBatch` only the two guards are proved, for a batch of one.
-/

namespace Solidity.Examples.Stress.ClonesFactory
local instance inInitialize : InContract := ⟨ClonesFactoryCreated⟩
open scoped Scoped

theorem cloneAndInitialize_effect : ⊢ dl!{
    [ uint x; unchecked { x = cloneCount + 1; }; uint e = creationFee * 1; address r = cloneAndInitialize(i, s, c); ]
      (r == c ∧ cloneOf[s] == c ∧ implementationOf[c] == i ∧ cloneCount == x ∧ msg.value == e) } := by sol_prove
theorem cloneAndInitialize_paused : ⊢ dl!{
    paused == true → [ address r = cloneAndInitialize(i, s, c); ] false } := by sol_prove
theorem cloneAndInitialize_unapproved : ⊢ dl!{
    isImplementation[i] == false → [ address r = cloneAndInitialize(i, s, c); ] false } := by sol_prove
theorem cloneAndInitialize_failed : ⊢ dl!{
    c == 0 → [ address r = cloneAndInitialize(i, s, c); ] false } := by sol_prove
/-- For a batch of one; a longer one is not stated. -/
theorem cloneBatch_paused : ⊢ dl!{ paused == true → [
    bytes32[] memory a = new bytes32[](1); a[0] = s; address[] memory b = new address[](1); b[0] = c;
    cloneBatch(i, a, b); ] false } := by sol_prove
theorem cloneBatch_unapproved : ⊢ dl!{ isImplementation[i] == false → [
    bytes32[] memory a = new bytes32[](1); a[0] = s; address[] memory b = new address[](1); b[0] = c;
    cloneBatch(i, a, b); ] false } := by sol_prove
end Solidity.Examples.Stress.ClonesFactory
