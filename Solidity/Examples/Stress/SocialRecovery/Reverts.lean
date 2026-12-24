import Solidity.Examples.Stress.SocialRecovery.Clauses
import Solidity.Examples.Stress.SocialRecovery.Contract

/-!
# When the wallet's functions revert

One theorem for each condition a function tests: called in it, the function has no run that returns.
Each stands alone, since `sol_prove` leaves the negated conjunction of them open (`Gaps.lean`).  Not
stated: the reverts by checked arithmetic (`guardianCount`, `approvals`, `block.timestamp + delay`).
The converse, that the function returns otherwise, is proved for the four `_returns`; the last example
is the first of the leaves that stop it for the rest.
-/

namespace Solidity.Examples.Stress.SocialRecovery

open scoped Scoped
local instance reverting : InContract := ⟨SocialRecovery⟩

theorem transferOwnership_auth : ⊢ dl!{ msg.sender != owner →
    [ transferOwnership(newOwner); ] false } := by sol_prove
theorem transferOwnership_zero : ⊢ dl!{ newOwner == 0 →
    [ transferOwnership(newOwner); ] false } := by sol_prove
theorem transferOwnership_same : ⊢ dl!{ newOwner == owner →
    [ transferOwnership(newOwner); ] false } := by sol_prove
theorem transferOwnership_guardian : ⊢ dl!{ isGuardian[newOwner] == true →
    [ transferOwnership(newOwner); ] false } := by sol_prove

theorem addGuardian_auth : ⊢ dl!{ msg.sender != owner →
    [ addGuardian(guardian); ] false } := by sol_prove
theorem addGuardian_zero : ⊢ dl!{ guardian == 0 → [ addGuardian(guardian); ] false } := by sol_prove
theorem addGuardian_owner : ⊢ dl!{ guardian == owner →
    [ addGuardian(guardian); ] false } := by sol_prove
theorem addGuardian_again : ⊢ dl!{ isGuardian[guardian] == true →
    [ addGuardian(guardian); ] false } := by sol_prove

theorem removeGuardian_auth : ⊢ dl!{ msg.sender != owner →
    [ removeGuardian(guardian); ] false } := by sol_prove
theorem removeGuardian_unknown : ⊢ dl!{ isGuardian[guardian] == false →
    [ removeGuardian(guardian); ] false } := by sol_prove
theorem removeGuardian_few : ⊢ dl!{ guardianCount <= threshold →
    [ removeGuardian(guardian); ] false } := by sol_prove

theorem setThreshold_auth : ⊢ dl!{ msg.sender != owner →
    [ setThreshold(newThreshold); ] false } := by sol_prove
theorem setThreshold_zero : ⊢ dl!{ newThreshold == 0 →
    [ setThreshold(newThreshold); ] false } := by sol_prove
theorem setThreshold_high : ⊢ dl!{ newThreshold > guardianCount →
    [ setThreshold(newThreshold); ] false } := by sol_prove

theorem cancelRecovery_auth : ⊢ dl!{ msg.sender != owner →
    [ cancelRecovery(); ] false } := by sol_prove
theorem cancelRecovery_none : ⊢ dl!{ recovery.proposedOwner == 0 →
    [ cancelRecovery(); ] false } := by sol_prove

theorem finalizeRecovery_none : ⊢ dl!{ recovery.proposedOwner == 0 →
    [ finalizeRecovery(); ] false } := by sol_prove
theorem finalizeRecovery_scheduled : ⊢ dl!{ recovery.readyAt == 0 →
    [ finalizeRecovery(); ] false } := by sol_prove
theorem finalizeRecovery_delayed : ⊢ dl!{ block.timestamp < recovery.readyAt →
    [ finalizeRecovery(); ] false } := by sol_prove

theorem proposeRecovery_auth : ⊢ dl!{ isGuardian[msg.sender] == false →
    [ proposeRecovery(newOwner); ] false } := by sol_prove
theorem proposeRecovery_active : ⊢ dl!{ recovery.proposedOwner != 0 →
    [ proposeRecovery(newOwner); ] false } := by sol_prove
theorem proposeRecovery_zero : ⊢ dl!{ newOwner == 0 →
    [ proposeRecovery(newOwner); ] false } := by sol_prove
theorem proposeRecovery_same : ⊢ dl!{ newOwner == owner →
    [ proposeRecovery(newOwner); ] false } := by sol_prove
theorem proposeRecovery_guardian : ⊢ dl!{ isGuardian[newOwner] == true →
    [ proposeRecovery(newOwner); ] false } := by sol_prove
theorem proposeRecovery_fresh : ⊢ dl!{ hasApproved[round][msg.sender] == true →
    [ proposeRecovery(newOwner); ] false } := by sol_prove

theorem approveRecovery_auth : ⊢ dl!{ isGuardian[msg.sender] == false →
    [ approveRecovery(newOwner); ] false } := by sol_prove
theorem approveRecovery_none : ⊢ dl!{ recovery.proposedOwner == 0 →
    [ approveRecovery(newOwner); ] false } := by sol_prove
theorem approveRecovery_other : ⊢ dl!{ recovery.proposedOwner != newOwner →
    [ approveRecovery(newOwner); ] false } := by sol_prove
theorem approveRecovery_fresh : ⊢ dl!{ hasApproved[round][msg.sender] == true →
    [ approveRecovery(newOwner); ] false } := by sol_prove

/-! ## Calls that return -/

theorem isRecoverable_returns : ⊢ dl!{ true → ⟨ isRecoverable(); ⟩ true } := by sol_auto
theorem receive_returns : ⊢ dl!{ true → ⟨ receive(); ⟩ true } := by sol_auto
theorem cancelRecovery_returns : ⊢ dl!{ msg.sender == owner ∧ recovery.proposedOwner != 0 →
    ⟨ cancelRecovery(); ⟩ true } := by sol_auto
theorem setThreshold_returns : ⊢ dl!{ msg.sender == owner ∧ newThreshold != 0 ∧
    newThreshold <= guardianCount → ⟨ setThreshold(newThreshold); ⟩ true } := by sol_auto

-- **Not closed**: that the updates of the path that returns are defined.
/--
error: sol_auto: no tactic closes leaf1:
  dl{ ∀ uint newOwner,
    msg.sender = find(storage, owner) ∧
        ¬newOwner = 0 ∧ ¬newOwner = find(storage, owner) ∧ find(storage, isGuardian[newOwner]) = false,
    { se1 := newOwner }, { se7 := find(storage, owner) }, { se6 := msg.sender != se7 }, se6 = false, { se3 := se1 },
    { se10 := se3 == 0 }, se10 = false, { se11 := find(storage, owner) }, { se9 := se3 == se11 },
    { se9 := se9 || false }, se9 = false, { se8 := find(storage, isGuardian[se3]) }, { se8 := se8 || false },
    se8 = false, { storage := delAt(storage, recovery) }, { se13 := find(storage, round) }, { se12 := se13 +% 1 },
    { storage := save(storage, round, se12) }, { se5 := se1 }, { storage := save(storage, owner, se5) } ⟹ true }
-/
#guard_msgs in
example : ⊢ dl!{ msg.sender == owner ∧ newOwner != 0 ∧ newOwner != owner ∧
    isGuardian[newOwner] == false → ⟨ transferOwnership(newOwner); ⟩ true } := by sol_auto

end Solidity.Examples.Stress.SocialRecovery
