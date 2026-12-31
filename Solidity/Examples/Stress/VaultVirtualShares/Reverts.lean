import Solidity.Examples.Stress.VaultVirtualShares.Contract

/-!
# When a call of the vault reverts, and when it returns

About `VaultVirtualSharesTry`; a token call leaves the vault's storage unchanged.
-/
namespace Solidity.Examples.Stress.VaultVirtualShares.Reverts
open scoped Scoped
local instance : InContract := ⟨VaultVirtualSharesTry⟩

/-- `setPaused(true)` by another account. -/
theorem setPaused_reverts : ⊢ dl!{ ¬(guardian = msg.sender) → [ setPaused(true); ] false } := by sol_prove
/-- … and it returns for the guardian. -/
theorem setPaused_returns : ⊢ dl!{ guardian = msg.sender → ⟨ setPaused(true); ⟩ true } := by sol_prove
/-- `setGuardian(n)` returns for the guardian and `n != 0`. -/
theorem setGuardian_returns : ⊢ dl!{ guardian = msg.sender ∧ ¬(n = 0) → ⟨ setGuardian(n); ⟩ guardian = n } := by
  sol_prove
/-- `approve(sp, v)` never reverts. -/
theorem approve_returns : ⊢ dl!{ ⟨ bool ok = approve(sp, v); ⟩ ok == true } := by sol_prove
/-- `transfer(t, v)` beyond the balance. -/
theorem transfer_reverts : ⊢ dl!{ balanceOf[msg.sender] < v → [ bool ok = transfer(t, v); ] false } := by sol_prove
/-- `transferFrom(f, t, v)` beyond a finite allowance. -/
theorem transferFrom_reverts_allowance : ⊢ dl!{ allowance[f][msg.sender] < v ∧
      ¬(allowance[f][msg.sender] = 115792089237316195423570985008687907853269984665640564039457584007913129639935) →
    [ bool ok = transferFrom(f, t, v); ] false } := by sol_prove
/-- `transferFrom(f, t, v)` beyond the balance. -/
theorem transferFrom_reverts_balance : ⊢ dl!{ balanceOf[f] < v →
    [ bool ok = transferFrom(f, t, v); ] false } := by sol_prove
/-- `redeem(s, r, o)` by another account, beyond a finite allowance. -/
theorem redeem_reverts_allowance : ⊢ dl!{ ¬(o = msg.sender) ∧ allowance[o][msg.sender] < s ∧
      ¬(allowance[o][msg.sender] = 115792089237316195423570985008687907853269984665640564039457584007913129639935) →
    [ uint a = redeem(s, r, o); ] false } := by sol_prove
/-- `redeem(s, r, o)` beyond the owner's shares. -/
theorem redeem_reverts_balance : ⊢ dl!{ balanceOf[o] < s →
    [ uint a = redeem(s, r, o); ] false } := by sol_prove
/-- `deposit` while paused. -/
theorem deposit_paused : ⊢ dl!{ paused = true → [ uint s = deposit(a, r); ] false } := by sol_prove
/-- `mint` while paused. -/
theorem mint_paused : ⊢ dl!{ paused = true → [ uint x = mint(s, r); ] false } := by sol_prove
/-- `withdraw` while paused. -/
theorem withdraw_paused : ⊢ dl!{ paused = true → [ uint s = withdraw(a, r, o); ] false } := by sol_prove
/-- `redeem` while paused. -/
theorem redeem_paused : ⊢ dl!{ paused = true → [ uint a = redeem(s, r, o); ] false } := by sol_prove
/-- A reentrant `deposit`. -/
theorem deposit_reentered : ⊢ dl!{ entered = true → [ uint s = deposit(a, r); ] false } := by sol_prove
/-- A reentrant `redeem`. -/
theorem redeem_reentered : ⊢ dl!{ entered = true → [ uint a = redeem(s, r, o); ] false } := by sol_prove

/-! Kernel-only axioms. -/
/-- info: 'Solidity.Examples.Stress.VaultVirtualShares.Reverts.redeem_reverts_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms redeem_reverts_allowance

end Solidity.Examples.Stress.VaultVirtualShares.Reverts
