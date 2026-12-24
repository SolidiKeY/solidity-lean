import Solidity.Examples.Stress.SocialRecovery.Clauses
import Solidity.Examples.Stress.SocialRecovery.Contract

/-!
# What each call does to the ownership and to a recovery

The box facts the ownership theorem needs (`Ownership.lean`), each by the standard automation.  A
ghost name (`w == owner`) carries a value over the call.
-/

namespace Solidity.Examples.Stress.SocialRecovery

open scoped Scoped
local instance changing : InContract := ⟨SocialRecovery⟩

theorem proposeRecovery_keeps : ⊢ dl!{ isGuardian[a] == true ∧ hasApproved[round][a] == true →
    [ proposeRecovery(newOwner); ] (isGuardian[a] == true ∧ hasApproved[round][a] == true) } := by sol_prove
theorem proposeRecovery_adds : ⊢ dl!{ n == recovery.approvals ∧ v == recovery.readyAt ∧ t == threshold ∧ d == delay ∧
    w == owner ∧ who == msg.sender ∧ time == block.timestamp →
    [ proposeRecovery(newOwner); ] (w == owner ∧ t == threshold ∧ d == delay ∧ recovery.approvals == n + 1 ∧
      isGuardian[who] == true ∧ hasApproved[round][who] == true ∧ (v == recovery.readyAt ∨
        (recovery.approvals == threshold ∧ recovery.readyAt == time + delay))) } := by sol_auto

theorem approveRecovery_keeps : ⊢ dl!{ isGuardian[a] == true ∧ hasApproved[round][a] == true →
    [ approveRecovery(newOwner); ] (isGuardian[a] == true ∧ hasApproved[round][a] == true) } := by sol_prove
theorem approveRecovery_adds : ⊢ dl!{ n == recovery.approvals ∧ v == recovery.readyAt ∧ t == threshold ∧ d == delay ∧
    w == owner ∧ who == msg.sender ∧ time == block.timestamp →
    [ approveRecovery(newOwner); ] (w == owner ∧ t == threshold ∧ d == delay ∧ recovery.approvals == n + 1 ∧
      isGuardian[who] == true ∧ hasApproved[round][who] == true ∧ (v == recovery.readyAt ∨
        (recovery.approvals == threshold ∧ recovery.readyAt == time + delay))) } := by sol_auto

/-- A recovery has a candidate, and approving keeps it. -/
theorem proposeRecovery_names : ⊢ dl!{ true →
    [ proposeRecovery(newOwner); ] recovery.proposedOwner != 0 } := by sol_prove
theorem approveRecovery_names : ⊢ dl!{ p == recovery.proposedOwner →
    [ approveRecovery(newOwner); ] p == recovery.proposedOwner } := by sol_prove

theorem addGuardian_ends : ⊢ dl!{ w == owner →
    [ addGuardian(guardian); ] (w == owner ∧ recovery.approvals == 0 ∧ recovery.readyAt == 0) } := by sol_prove
theorem removeGuardian_ends : ⊢ dl!{ w == owner →
    [ removeGuardian(guardian); ] (w == owner ∧ recovery.approvals == 0 ∧ recovery.readyAt == 0) } := by sol_prove
theorem setThreshold_ends : ⊢ dl!{ w == owner →
    [ setThreshold(newThreshold); ] (w == owner ∧ recovery.approvals == 0 ∧ recovery.readyAt == 0) } := by sol_prove
theorem cancelRecovery_ends : ⊢ dl!{ w == owner →
    [ cancelRecovery(); ] (w == owner ∧ recovery.approvals == 0 ∧ recovery.readyAt == 0) } := by sol_prove
theorem finalizeRecovery_ends : ⊢ dl!{ w == recovery.proposedOwner →
    [ finalizeRecovery(); ] (w == owner ∧ recovery.approvals == 0 ∧ recovery.readyAt == 0) } := by sol_prove
theorem transferOwnership_ends : ⊢ dl!{ true →
    [ transferOwnership(newOwner); ] (recovery.approvals == 0 ∧ recovery.readyAt == 0) } := by sol_prove

end Solidity.Examples.Stress.SocialRecovery
