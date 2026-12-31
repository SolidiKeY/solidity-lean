import Solidity.Examples.Stress.CdpVault.Contract
/-!
# CdpVault: what the standard automation proves

About `CdpVaultTry`, on runs that commit. Whole written specs (`spec!{ f }`, the `@custom:key`
clauses): the owner's functions, `deposit`, `_isSafe`, and `isLiquidatable`, whose spec is weak: it
says only that an account without debt is not liquidatable, as no clause can name the oracle's
answer. Of the others only clauses, here and in `Liquidate.lean`. Not proved by any file:
* constructor: the checks on its arguments, and that flags, totals and positions start at zero.
* `mint`: the new total debt, its ceiling and the price being nonzero as postconditions, the frame.
* `withdraw`: the new total collateral of an account with debt, the frame.
* `repay`: the debt it leaves the caller, and the rest of the frame.
-/
namespace Solidity.Examples.Stress.CdpVault.Specs
open scoped Scoped
local instance : InContract := ⟨CdpVaultTry⟩
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_auto
theorem setDebtCeiling_spec : ⊢ spec!{ setDebtCeiling } := by sol_auto
theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_auto
theorem acceptOwnership_spec : ⊢ spec!{ acceptOwnership } := by sol_auto
theorem isLiquidatable_spec : ⊢ spec!{ isLiquidatable } := by sol_auto
theorem isSafe_spec : ⊢ spec!{ _isSafe } := by sol_auto
theorem deposit_spec : ⊢ spec!{ deposit } := by sol_prove; all_goals (sol_leaf; sol_spec_close)
theorem constructor_stores : ⊢ dl!{ true → [ constructor(p, q, r, m); ]
    (oracle == p ∧ stable == q ∧ minRatio == r ∧ debtCeiling == m ∧ owner == msg.sender) } := by sol_prove
/-! A call reverts: no run of it from such a state commits. -/
theorem withdraw_zero : ⊢ dl!{ a == 0 → [ withdraw(a); ] false } := by sol_prove
theorem withdraw_excess : ⊢ dl!{ positions[msg.sender].collateral < a → [ withdraw(a); ] false } := by sol_prove
theorem withdraw_reentered : ⊢ dl!{ entered == true → [ withdraw(a); ] false } := by sol_prove
theorem mint_paused : ⊢ dl!{ paused == true → [ mint(a); ] false } := by sol_prove
theorem mint_small : ⊢ dl!{ positions[msg.sender].debt + a < 100000000000000000000 → [ mint(a); ] false } := by sol_prove
theorem mint_ceiling : ⊢ dl!{ totalDebt + a > debtCeiling → [ mint(a); ] false } := by sol_prove
theorem repay_excess : ⊢ dl!{ positions[msg.sender].debt < a → [ repay(a); ] false } := by sol_prove
/-- A withdrawal without debt lowers the total collateral. -/
theorem withdraw_total : ⊢ dl!{ positions[msg.sender].debt == 0 ∧ t == totalCollateral → [ withdraw(a); ]
    totalCollateral == t - a } := by sol_prove
/-- `repay` lowers the total debt, leaves no debt below the minimum and no other debt changed. -/
theorem repay_total : ⊢ dl!{ ¬(o = msg.sender) ∧ t == totalDebt ∧ c == positions[o].debt → [ repay(a); ]
    (totalDebt == t - a ∧ (positions[msg.sender].debt == 0 ∨ positions[msg.sender].debt >= 100000000000000000000) ∧
      positions[o].debt == c) } := by sol_prove
end Solidity.Examples.Stress.CdpVault.Specs
