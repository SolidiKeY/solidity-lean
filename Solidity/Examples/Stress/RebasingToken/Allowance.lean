import Solidity.Examples.Stress.RebasingToken.Contract

/-!
# RebasingToken: `transferFrom`, the allowance, the kept words and the reverts
-/
namespace Solidity.Examples.Stress.RebasingToken
open scoped Scoped
theorem transferFrom_true : ⊢ dl!{ [ bool ok = transferFrom(holder, to, amount); ] ok == true } := by sol_prove
theorem transferFrom_allowance_wrapped : ⊢ dl!{ allowance[holder][msg.sender] = l0 ∧ l1 = l0 -% amount ∧ l0 != 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    [ bool ok = transferFrom(holder, to, amount); ] allowance[holder][msg.sender] = l1 } := by sol_prove
/-- A finite allowance falls by `amount`. -/
theorem transferFrom_allowance : ⊨ᶠ dl!{ allowance[holder][msg.sender] = l0 ∧ l0 = l1 + amount ∧ l0 != 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    [ bool ok = transferFrom(holder, to, amount); ] allowance[holder][msg.sender] = l1 } := fun σ a b c d e h => transferFrom_allowance_wrapped.sound σ a b c d e ⟨h.1, subExact h.2.1, h.2.2⟩
/-- An allowance of `2^256 - 1` is kept. -/
theorem transferFrom_allowance_max : ⊢ dl!{ allowance[holder][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
    [ bool ok = transferFrom(holder, to, amount); ] allowance[holder][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 } := by sol_prove
/-- Allowances by other holders are kept. -/
theorem transferFrom_otherHolder : ⊢ dl!{ allowance[e][d] = l0 ∧ e != holder → [ bool ok = transferFrom(holder, to, amount); ] allowance[e][d] = l0 } := by sol_prove
/-- Allowances to other spenders are kept. -/
theorem transferFrom_otherSpender : ⊢ dl!{ allowance[e][d] = l0 ∧ d != msg.sender → [ bool ok = transferFrom(holder, to, amount); ] allowance[e][d] = l0 } := by sol_prove
/-- No scalar word changes. -/
theorem transferFrom_keeps : ⊢ dl!{ ONE = u ∧ owner = o ∧ pendingOwner = p ∧ paused = false ∧ index = i ∧ totalShares = t0 →
    [ bool ok = transferFrom(holder, to, amount); ] ONE = u ∧ owner = o ∧ pendingOwner = p ∧ paused = false ∧ index = i ∧ totalShares = t0 } := by sol_prove
theorem transferFrom_paused : ⊢ dl!{ paused == true → [ bool ok = transferFrom(holder, to, amount); ] false } := by sol_prove
theorem transferFrom_overAllowance : ⊢ dl!{ allowance[holder][msg.sender] != 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ allowance[holder][msg.sender] < amount → [ bool ok = transferFrom(holder, to, amount); ] false } := by sol_prove
theorem transferFrom_noIndex : ⊢ dl!{ index == 0 → [ bool ok = transferFrom(holder, to, amount); ] false } := by sol_prove
theorem transferFrom_toZero : ⊢ dl!{ to == 0 → [ bool ok = transferFrom(holder, to, amount); ] false } := by sol_prove
theorem transferFrom_short : ⊢ dl!{ x = amount * ONE / index ∧ sharesOf[holder] < x → [ bool ok = transferFrom(holder, to, amount); ] false } := by sol_prove
end Solidity.Examples.Stress.RebasingToken
