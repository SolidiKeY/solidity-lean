import Solidity.Examples.Stress.LendingPool.Import

/-!
# The lending pool: what is proved of the operations that move tokens

The annotated specifications of `deposit`, `withdraw`, `borrow`, `repay`, `liquidate`, `collectReserves`,
`setParameters` and `_repay` are not proved (`Gaps.lean`).  These are clauses that are.  The annotations
are themselves partial: they leave out the depositor's share credit, the principal and total a `borrow` or
`repay` leaves, the shares `liquidate` seizes, and the reserves `collectReserves` takes.

* Runs that return only (the box): nothing here says that a call succeeds.
* The token's code does not call back into the pool: `⊢` reads an external call so.
* The premise `block.timestamp - lastAccrual == 0`, "accrued" below, restricts a theorem to a pool already
  accrued in this block, so `accrue()` returns at once.  It is a real restriction.
-/
namespace Solidity.Examples.Stress.LendingPool.Adapted
local instance operationsContract : InContract := ⟨LendingPool⟩
open scoped Scoped

/-- `deposit`, accrued: cash grows by the assets and the supply by the shares, which are not zero; another account's
shares are kept; not while paused.  Missing: the depositor's own share credit, the share price. -/
theorem deposit_moves : ⊢ dl!{ block.timestamp - lastAccrual == 0 → c0 == cash → S0 == totalShares →
    x0 == sharesOf[o] → [ uint s = deposit(assets); ]
    (cash == c0 + assets ∧ totalShares == S0 + s ∧ (o != msg.sender → sharesOf[o] == x0) ∧ s > 0 ∧
      locked == false ∧ paused == false) } := by sol_prove

/-- `deposit`, accrued, keeps the borrows, the reserves, the index and every loan. -/
theorem deposit_keeps : ⊢ dl!{ block.timestamp - lastAccrual == 0 → B0 == totalBorrows → R0 == reserves →
    I0 == borrowIndex → p0 == loans[o].principal → i0 == loans[o].index → [ uint s = deposit(assets); ]
    (totalBorrows == B0 ∧ reserves == R0 ∧ borrowIndex == I0 ∧ loans[o].principal == p0 ∧
      loans[o].index == i0) } := by sol_prove

/-- `deposit` reverts while the lock is held. -/
theorem deposit_locked : ⊢ dl!{ locked == true → [ deposit(assets); ] false } := by sol_prove

/-- `withdraw` reverts while the lock is held. -/
theorem withdraw_locked : ⊢ dl!{ locked == true → [ withdraw(shares); ] false } := by sol_prove

/-- `borrow` reverts while the lock is held. -/
theorem borrow_locked : ⊢ dl!{ locked == true → [ borrow(amount); ] false } := by sol_prove

/-- `borrow` reverts while paused. -/
theorem borrow_paused : ⊢ dl!{ paused == true → [ borrow(amount); ] false } := by sol_prove

/-- `borrow`, accrued, reverts on an empty pool. -/
theorem borrow_empty : ⊢ dl!{ block.timestamp - lastAccrual == 0 → cash == 0 → [ borrow(amount); ] false } := by
  sol_prove

/-- `repay`, accrued, reverts on a zero amount. -/
theorem repay_zero : ⊢ dl!{ block.timestamp - lastAccrual == 0 → amount == 0 → [ repay(amount); ] false } := by
  sol_prove

/-- `repay`, accrued, reverts for an account without a loan. -/
theorem repay_noLoan : ⊢ dl!{ block.timestamp - lastAccrual == 0 → loans[msg.sender].principal == 0 →
    [ repay(amount); ] false } := by sol_prove

/-- The private `_repay`, shared by `repay` and `liquidate`, adds the amount to the cash. -/
theorem _repay_cash : ⊨ᶠ dl!{ c0 == cash → [ _repay(b, amount); ] cash == c0 + amount } := by
  sol_symex; sol_merge; sol_decide

/-- `liquidate` reverts while paused. -/
theorem liquidate_paused : ⊢ dl!{ paused == true → [ liquidate(b, amount); ] false } := by sol_prove

/-- `liquidate` reverts while the lock is held. -/
theorem liquidate_locked : ⊢ dl!{ locked == true → [ liquidate(b, amount); ] false } := by sol_prove

/-- `liquidate`, accrued, reverts for a borrower without a loan. -/
theorem liquidate_noLoan : ⊢ dl!{ block.timestamp - lastAccrual == 0 → loans[b].principal == 0 →
    [ uint s = liquidate(b, amount); ] false } := by sol_prove

/-- `collectReserves`, accrued: by the owner only, to a non-zero address, and the reserves fall by the amount.
Missing: the cash. -/
theorem collectReserves_reserves : ⊢ dl!{ block.timestamp - lastAccrual == 0 → R0 == reserves →
    [ collectReserves(b, amount); ] (reserves == R0 - amount ∧ msg.sender == owner ∧ b != 0) } := by
  sol_prove

/-- `setParameters`: by the owner only, each share at most one, the four parameters set, and no account's
shares changed.  From any state.  Missing: what its `accrue()` did. -/
theorem setParameters_sets : ⊢ dl!{ x0 == sharesOf[o] → [ setParameters(r, f, k, n); ]
    (msg.sender == owner ∧ f <= 1000000000000000000 ∧ k <= 1000000000000000000 ∧
      n <= 1000000000000000000 ∧ ratePerSecond == r ∧ reserveFactor == f ∧ collateralFactor == k ∧
      liquidationBonus == n ∧ sharesOf[o] == x0) } := by sol_prove

/-- The theorems of this module together, for one axiom pin. -/
def operations_checked :=
  And.intro deposit_moves <| And.intro deposit_keeps <| And.intro deposit_locked <| And.intro
    withdraw_locked <| And.intro borrow_locked <| And.intro borrow_paused <| And.intro borrow_empty
    <| And.intro repay_zero <| And.intro repay_noLoan <| And.intro _repay_cash <| And.intro
    liquidate_paused <| And.intro liquidate_locked <| And.intro liquidate_noLoan <| And.intro
    collectReserves_reserves <| setParameters_sets

/--
info: 'Solidity.Examples.Stress.LendingPool.Adapted.operations_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms operations_checked

end Solidity.Examples.Stress.LendingPool.Adapted
