import Solidity.Examples.Stress.ClonesFactory.Source

/-!
# Stress test, ClonesFactory: `clone`

Proved of `ClonesFactoryCreated`, clause by clause, as in `Deterministic.lean`.
-/

namespace Solidity.Examples.Stress.ClonesFactory
local instance inClone : InContract := ⟨ClonesFactoryCreated⟩
open scoped Scoped

theorem clone_effect : ⊢ dl!{
    [ uint x; unchecked { x = cloneCount + 1; }; uint e = creationFee * 1; address r = clone(i, c); ]
      (r == c ∧ implementationOf[c] == i ∧ cloneCount == x ∧ msg.value == e) } := by sol_prove
/-- Every salt entry and the configuration are kept. -/
theorem clone_frame : ⊢ dl!{
    (cloneOf[t] == v ∧ owner == o ∧ pendingOwner == p ∧ creationFee == f) → [ address r = clone(i, c); ]
      (cloneOf[t] == v ∧ owner == o ∧ pendingOwner == p ∧ creationFee == f) } := by sol_prove
theorem clone_paused : ⊢ dl!{ paused == true → [ address r = clone(i, c); ] false } := by sol_prove
theorem clone_unapproved : ⊢ dl!{ isImplementation[i] == false → [ address r = clone(i, c); ] false } := by sol_prove
theorem clone_failed : ⊢ dl!{ c == 0 → [ address r = clone(i, c); ] false } := by sol_prove

end Solidity.Examples.Stress.ClonesFactory
