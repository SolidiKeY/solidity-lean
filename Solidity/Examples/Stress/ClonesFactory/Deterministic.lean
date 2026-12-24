import Solidity.Examples.Stress.ClonesFactory.Source

/-!
# Stress test, ClonesFactory: `cloneDeterministic` and `_deploy`

Proved of `ClonesFactoryCreated` (`Source.lean`), for every address `c` the creation may return. The
combined `spec!{ … }` of a `payable` function stays open (`Blockers.lean`), so it is proved clause by
clause; "the exact fee" is `creationFee * 1`, as `_checkRequest(implementation, 1)` computes it.
-/

namespace Solidity.Examples.Stress.ClonesFactory
local instance inDeterministic : InContract := ⟨ClonesFactoryCreated⟩
open scoped Scoped
/-- `_deploy`: the salt was free, and now names the returned clone, which is not `0`. -/
theorem deploy_spec : ⊢ spec!{ _deploy } := by sol_prove
/-- The clone is returned and recorded under its salt, for exactly the fee. -/
theorem cloneDeterministic_effect : ⊢ dl!{
    [ uint x; unchecked { x = cloneCount + 1; }; uint e = creationFee * 1; address r = cloneDeterministic(i, s, c); ]
      (r == c ∧ cloneOf[s] == c ∧ implementationOf[c] == i ∧ cloneCount == x ∧ msg.value == e) } := by sol_prove
/-- The configuration is kept. -/
theorem cloneDeterministic_frame : ⊢ dl!{
    (owner == o ∧ pendingOwner == p ∧ creationFee == f) → [ address r = cloneDeterministic(i, s, c); ]
      (owner == o ∧ pendingOwner == p ∧ creationFee == f) } := by sol_prove
theorem cloneDeterministic_keeps_approved : ⊢ dl!{
    isImplementation[a] == true ∧ paused == false → [ address r = cloneDeterministic(i, s, c); ]
      (isImplementation[a] == true ∧ paused == false) } := by sol_prove
theorem cloneDeterministic_keeps_unapproved : ⊢ dl!{
    isImplementation[a] == false → [ address r = cloneDeterministic(i, s, c); ] isImplementation[a] == false } := by sol_prove
theorem cloneDeterministic_keeps_other : ⊢ dl!{
    cloneOf[t] == v ∧ t != s → [ address r = cloneDeterministic(i, s, c); ] cloneOf[t] == v } := by sol_prove
theorem cloneDeterministic_paused : ⊢ dl!{
    paused == true → [ address r = cloneDeterministic(i, s, c); ] false } := by sol_prove
theorem cloneDeterministic_unapproved : ⊢ dl!{
    isImplementation[i] == false → [ address r = cloneDeterministic(i, s, c); ] false } := by sol_prove
theorem cloneDeterministic_failed : ⊢ dl!{
    c == 0 → [ address r = cloneDeterministic(i, s, c); ] false } := by sol_prove
end Solidity.Examples.Stress.ClonesFactory
