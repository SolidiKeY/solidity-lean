import Solidity.Examples.Stress.RewardAccumulator.Property

/-! # Stress test: a staking contract with accumulated rewards per share

`RewardAccumulator/Contract.lean` has the contract, how it is imported, and the
two refusals. `RewardAccumulator/Property.lean` derives the
contract-wide bound on pending rewards from a condition `Inv` on the storage.
`Inv` is a hypothesis there: it is not yet proved of the deployed storage, nor
kept by any function, so the contract-wide property is still open. This file has what
`sol_auto` or `sol_prove` proves of the port's external functions: the
`ensures` clauses of six, and for the other functions the guards that come first.
`massUpdatePools` has no guard, so nothing here is about it.

An obligation is a box: it says what holds if the call returns. "It reverts
when `g`" is therefore `g → [ call ] false`, or an `ensures` clause that
contradicts `g`.

A token call answers from the transaction's table and the token never calls
back. What is proved here of `emergencyWithdraw` therefore assumes a token that
does not re-enter: `updatePool` has no reentrancy guard, so a token that called
it during the transfer could change the accumulator, the last reward time and
`totalEmitted`, which the clauses say are kept. -/

namespace Solidity.Examples.Stress.RewardAccumulator
local instance : InContract := ⟨RewardAccumulator⟩
open scoped Scoped

/-! ## The functions with `ensures` clauses

The clauses say what changes, when the call reverts, and part of what is kept.
They do not mention:

* the constructor: `_entered` and `positions`;
* `transferOwnership`, `acceptOwnership`, `setPaused`: `rewardToken` (immutable),
  `_entered`, `positions` and the contents of `pools`;
* `emergencyWithdraw`: `rewardToken`, `paused`, `pendingOwner`, `rewardPerSecond`,
  `totalAllocPoint`, the pool's `stakeToken`, the positions of other accounts,
  the other pools and the token transfer;
* `poolCount`: any state variable but the length of `pools`. -/

theorem constructor_spec : ⊢ spec!{ constructor } := by sol_auto
theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_auto
theorem acceptOwnership_spec : ⊢ spec!{ acceptOwnership } := by sol_auto
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_auto
theorem poolCount_spec : ⊢ spec!{ poolCount } := by sol_auto
theorem emergencyWithdraw_spec : ⊢ spec!{ emergencyWithdraw } := by sol_auto

/-! ## When the other functions revert

Every function below runs `updatePool`, or a loop over it, or reads the pool's
reward. Only the guards that come before that are specified here, and one case
of `setRewardPerSecond` in which the loop does nothing. -/

theorem setRewardPerSecond_owner : ⊢ dl!{ owner != msg.sender → [ setRewardPerSecond(rate); ] false } := by sol_prove
theorem addPool_owner : ⊢ dl!{ owner != msg.sender → [ addPool(token, points); ] false } := by sol_prove
/-- A Solidity address is a word here, so the zero address is 0. -/
theorem addPool_zero : ⊢ dl!{ token == 0 → [ addPool(token, points); ] false } := by sol_prove
theorem setPool_owner : ⊢ dl!{ owner != msg.sender → [ setPool(pid, points); ] false } := by sol_prove
theorem setPool_exists : ⊢ dl!{ pid >= pools.length → [ setPool(pid, points); ] false } := by sol_prove
theorem updatePool_exists : ⊢ dl!{ pid >= pools.length → [ updatePool(pid); ] false } := by sol_prove
theorem pendingReward_exists :
    ⊢ dl!{ pid >= pools.length → [ uint r = pendingReward(pid, account); ] false } := by sol_prove
theorem deposit_paused : ⊢ dl!{ paused == true → [ deposit(pid, units); ] false } := by sol_prove
theorem deposit_locked : ⊢ dl!{ _entered != 0 → [ deposit(pid, units); ] false } := by sol_prove
theorem withdraw_locked : ⊢ dl!{ _entered != 0 → [ withdraw(pid, units); ] false } := by sol_prove
theorem harvest_locked : ⊢ dl!{ _entered != 0 → [ harvest(pid); ] false } := by sol_prove
/-- With no pool the loop does nothing, so the rate is set. -/
theorem setRewardPerSecond_empty :
    ⊢ dl!{ owner == msg.sender → pools.length == 0 → [ setRewardPerSecond(rate); ] rewardPerSecond == rate } := by
  sol_prove

/-! ## A guard `sol_prove` does not use

`pid >= pools.length` above is written as the contract writes it. With
`pools.length <= pid` the proofs were only measured not to finish. Checked here
is the same mismatch without the contract, which `sol_auto` does close: -/

example : ⊢ dl!{ y <= x → [ bool b = x >= y; ] b == true } := by
  fail_if_success (solve | sol_prove)
  sol_auto
theorem same_comparison : ⊢ dl!{ x >= y → [ bool b = x >= y; ] b == true } := by sol_prove

/-! ## Axioms -/

/-- info: 'Solidity.Examples.Stress.RewardAccumulator.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructor_spec
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.transferOwnership_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transferOwnership_spec
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.acceptOwnership_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms acceptOwnership_spec
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.setPaused_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setPaused_spec
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.poolCount_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms poolCount_spec
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.emergencyWithdraw_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emergencyWithdraw_spec
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.setPool_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setPool_exists
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.pendingReward_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pendingReward_exists
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.deposit_locked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_locked
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.setRewardPerSecond_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setRewardPerSecond_empty
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.pending_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pending_nonneg
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.pending_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pending_bound

/-- info: 'Solidity.Examples.Stress.RewardAccumulator.addPool_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms addPool_zero
end Solidity.Examples.Stress.RewardAccumulator
