import Solidity.Examples.Stress.SocialRecovery.Clauses
import Solidity.Examples.Stress.SocialRecovery.Contract

/-!
# The owner's functions against their NatSpec

`⊢ spec!{ f }` is `f`'s obligation from the `@custom:key` clauses of `SocialRecovery.sol`: from the
three contract invariants, what changes, what is kept (`assignable`) and the invariants again, on
every run that returns.  Which runs revert, and the events (the import drops them), are not part of
it.  The invariants are kept, not established: the constructor is refused.  The standard automation closes `transferOwnership`, `cancelRecovery` and
the view `isRecoverable`.  The others are walked by the standard strategy (`sol_parts`), and each
leaf is decided from the premises named (`Clauses.lean`).
-/

namespace Solidity.Examples.Stress.SocialRecovery

open scoped Scoped
local instance owned : InContract := ⟨SocialRecovery⟩

theorem transferOwnership_ok : ⊢ spec!{ transferOwnership } := by sol_prove
theorem cancelRecovery_ok : ⊢ spec!{ cancelRecovery } := by sol_prove
theorem isRecoverable_ok : ⊢ spec!{ isRecoverable } := by sol_auto

noncomputable def threshold_leaves : Parts (⊢ spec!{ setThreshold }) := by sol_parts
theorem threshold_0 : threshold_leaves.1.getD 0 True := by impossible [0]
theorem threshold_1 : threshold_leaves.1.getD 1 True := by from_premises [0, 1, 2, 3]
theorem setThreshold_ok : ⊢ spec!{ setThreshold } :=
  threshold_leaves.2 ⟨threshold_0, threshold_1, trivial⟩

noncomputable def add_leaves : Parts (⊢ spec!{ addGuardian }) := by sol_parts
theorem add_0 : add_leaves.1.getD 0 True := by impossible [0]
theorem add_1 : add_leaves.1.getD 1 True := by impossible [1]
theorem add_2 : add_leaves.1.getD 2 True := by impossible [0]
theorem add_3 : add_leaves.1.getD 3 True := by
  leaf [2]
  · from_premises [0, 3, 4]
  · counter le_succ; from_premises [4]
theorem addGuardian_ok : ⊢ spec!{ addGuardian } :=
  add_leaves.2 ⟨add_0, add_1, add_2, add_3, trivial⟩

noncomputable def remove_leaves : Parts (⊢ spec!{ removeGuardian }) := by sol_parts
theorem remove_0 : remove_leaves.1.getD 0 True := by
  leaf [2, 8]
  · from_premises [1, 2, 3]
  · refine .andRight ?_ ?_
    · counter le_pred; from_premises [0]
    · counter pred_of_wrap; from_premises [0]
theorem removeGuardian_ok : ⊢ spec!{ removeGuardian } := remove_leaves.2 ⟨remove_0, trivial⟩

end Solidity.Examples.Stress.SocialRecovery
