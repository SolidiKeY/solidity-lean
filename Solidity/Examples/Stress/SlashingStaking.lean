import Solidity.Examples.Stress.SlashingStaking.Blockers
import Solidity.Examples.Stress.SlashingStaking.Books

/-!
# Stress test: SlashingStaking

A staking contract with an unbonding queue whose `slash` also cuts the queued entries. `Source.lean`
imports it and lists what is refused, `Books.lean` proves that staked plus unbonding is the token
balance less the slashed amount, `Blockers.lean` has the refusals and proof failures in small. This
file is what `sol_auto` and `sol_prove` prove of each function, always of the runs that commit:
no theorem says when a call succeeds. `stake` and `sweepSlashed` satisfy the whole specification
written in the source; missing are
* constructor: nonzero `slasher_` and `treasury_`, `!paused` and zero totals in the end;
* `unstake`: that `amount` is positive and was staked and the caller's new stake;
* `setSlasher`, `setPaused`, `pendingEntries`, `unbondingAt`: that nothing else is written;
* `withdraw`, `slash`: all but the sum of the totals and the payment, which `Books.lean` has.
  The clause on each queued entry after `slash` needs a loop invariant with `\old`.
-/
namespace Solidity.Examples.Stress.SlashingStaking
open scoped Scoped
/-! ## The source as written -/
section Unchanged
local instance : InContract := ⟨SlashingStaking⟩
/-- The constructor stores its arguments and the caller as owner. -/
theorem constructor_stores : ⊢ dl!{ [ constructor(t, s, r, p); ] (owner == msg.sender ∧
    slasher == s ∧ token == t ∧ treasury == r ∧ unbondingPeriod == p) } := by sol_auto
/-- `unstake(n)` moves `n` from the staked to the unbonding total and leaves other stakes. -/
theorem unstake_moves : ⊢ dl!{ x == totalStaked && y == totalUnbonding && z == totalSlashed &&
    w != msg.sender && s == stakeOf[w] → [ unstake(n); ] (totalStaked == x - n ∧ totalUnbonding == y + n ∧
    totalSlashed == z ∧ stakeOf[w] == s) } := by sol_auto
/-- `unstake(n)` appends one entry, of `n`, releasable after the unbonding period. -/
theorem unstake_enqueues : ⊢ dl!{ l == _queue[msg.sender].length && p == unbondingPeriod →
    [ unstake(n); ] (_queue[msg.sender].length == l + 1 ∧ _queue[msg.sender][l].amount == n ∧
    _queue[msg.sender][l].releaseTime == block.timestamp + p) } := by sol_auto
/-- Only the owner sets the slasher, to a nonzero address. -/
theorem setSlasher_sets : ⊢ dl!{ o == owner → [ setSlasher(s); ] (o == msg.sender ∧
    slasher == s ∧ s != 0) } := by sol_auto
/-- Only the owner pauses, and the slasher and the totals stay. -/
theorem setPaused_sets : ⊢ dl!{ ∀ bool b; (o == owner && s == slasher && x == totalStaked &&
    y == totalUnbonding && z == totalSlashed → [ setPaused(b); ] (o == msg.sender ∧
    paused == b ∧ slasher == s ∧ totalStaked == x ∧ totalUnbonding == y ∧
    totalSlashed == z)) } := by sol_auto
/-- `pendingEntries` returns the length of the queue past its head. -/
theorem pendingEntries_counts : ⊢ dl!{ [ uint256 r = pendingEntries(w); ]
    r == _queue[w].length - _head[w] } := by sol_auto
/-- `unbondingAt` returns the entry. -/
theorem unbondingAt_reads : ⊢ dl!{ [ (uint256 a, uint256 b) = unbondingAt(w, i); ]
    (a == _queue[w][i].amount ∧ b == _queue[w][i].releaseTime) } := by sol_auto
end Unchanged
/-! ## With the token calls in `try` form -/
section TokenCalls
local instance : InContract := ⟨SlashingStakingTry⟩
/-- `stake` satisfies its specification. -/
theorem stake_spec : ⊢ spec!{ stake } := by sol_prove
/-- `sweepSlashed` satisfies its specification. -/
theorem sweepSlashed_spec : ⊢ spec!{ sweepSlashed } := by sol_prove
end TokenCalls

/-- Uses every theorem above, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @constructor_stores; have := @unstake_moves; have := @unstake_enqueues; have := @setSlasher_sets;
  have := @pendingEntries_counts; have := @unbondingAt_reads; have := @stake_spec; have := @sweepSlashed_spec
  have := @setPaused_sets; have := @debit_checked; have := @direct_total
  have := @pointerWithGhost_total; have := @unframed_total; trivial
/-- info: 'Solidity.Examples.Stress.SlashingStaking.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.Stress.SlashingStaking
