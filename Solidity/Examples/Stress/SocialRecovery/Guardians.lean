import Solidity.Examples.Stress.SocialRecovery.Clauses
import Solidity.Examples.Stress.SocialRecovery.Contract

/-! # The recovery's functions against their NatSpec

As in `Owner.lean`: walked by `sol_parts`, each leaf decided from the premises named. -/

namespace Solidity.Examples.Stress.SocialRecovery

open scoped Scoped
local instance guarded : InContract := ⟨SocialRecovery⟩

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
