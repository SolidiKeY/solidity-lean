import Solidity.Examples.Stress.SocialRecovery.Clauses
import Solidity.Examples.Stress.SocialRecovery.Contract

/-!
# Each function of the wallet against its NatSpec

`⊢ spec!{ f }` is `f`'s obligation from the `@custom:key` clauses of `SocialRecovery.sol`: from the
three contract invariants, what changes, what is kept (`assignable`) and the invariants again, on
every run that returns.  The standard automation closes `transferOwnership`, `cancelRecovery` and
`isRecoverable`.  The other six are walked by the standard strategy (`sol_parts`), and each leaf is
decided from the premises named (`Clauses.lean`).
-/

namespace Solidity.Examples.Stress.SocialRecovery

local instance : InContract := ⟨SocialRecovery⟩
open scoped Scoped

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

noncomputable def finalize_leaves : Parts (⊢ spec!{ finalizeRecovery }) := by sol_parts
theorem finalize_0 : finalize_leaves.1.getD 0 True := by impossible [0]
theorem finalize_1 : finalize_leaves.1.getD 1 True := by
  leaf [7]
  · from_premises [0, 1, 2, 3]
  · from_premises [1, 3] split
theorem finalizeRecovery_ok : ⊢ spec!{ finalizeRecovery } :=
  finalize_leaves.2 ⟨finalize_0, finalize_1, trivial⟩

noncomputable def approve_leaves : Parts (⊢ spec!{ approveRecovery }) := by sol_parts
/-- The last approval needed. -/
theorem approve_0 : approve_leaves.1.getD 0 True := by
  leaf [4]
  · from_premises [0, 1, 3, 4, 5, 6, 7]
  · counter ge_of_eq; from_premises [1]
/-- Any other approval. -/
theorem approve_1 : approve_leaves.1.getD 1 True := by
  leaf [4]
  · from_premises [0, 2, 3, 4, 5, 6]
  · counter ge_succ; from_premises [6] split
theorem approveRecovery_ok : ⊢ spec!{ approveRecovery } :=
  approve_leaves.2 ⟨approve_0, approve_1, trivial⟩

noncomputable def propose_leaves : Parts (⊢ spec!{ proposeRecovery }) := by sol_parts
theorem propose_0 : propose_leaves.1.getD 0 True := by impossible [4]
theorem propose_1 : propose_leaves.1.getD 1 True := by impossible [3]
theorem propose_2 : propose_leaves.1.getD 2 True := by impossible [5]
theorem propose_3 : propose_leaves.1.getD 3 True := by impossible [4]
theorem propose_4 : propose_leaves.1.getD 4 True := by impossible [4]
theorem propose_5 : propose_leaves.1.getD 5 True := by impossible [3]
/-- The proposer alone is the quorum. -/
theorem propose_6 : propose_leaves.1.getD 6 True := by
  leaf [4, 9, 12]
  · from_premises [0, 1, 2, 5, 6, 7, 8, 9]
  · from_premises [1, 7, 9] split
/-- More approvals are needed. -/
theorem propose_7 : propose_leaves.1.getD 7 True := by
  leaf [4, 9, 11, 12]
  · from_premises [4, 5, 6, 7, 8]
  · from_premises [0, 6, 8] split
theorem proposeRecovery_ok : ⊢ spec!{ proposeRecovery } :=
  propose_leaves.2 ⟨propose_0, propose_1, propose_2, propose_3, propose_4, propose_5, propose_6,
    propose_7, trivial⟩

end Solidity.Examples.Stress.SocialRecovery
