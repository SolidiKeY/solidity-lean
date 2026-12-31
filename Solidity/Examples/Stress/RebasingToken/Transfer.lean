import Solidity.Examples.Stress.RebasingToken.Contract

/-!
# RebasingToken: `transfer`

As `transferShares`, for the `x = amount * ONE / index` shares that `toShares` returns: the
value that arrives is `amount` rounded down to whole shares.
-/
namespace Solidity.Examples.Stress.RebasingToken
open scoped Scoped
theorem transfer_true : ⊢ dl!{ [ bool ok = transfer(to, amount); ] ok == true } := by sol_prove
theorem transfer_debits_wrapped : ⊢ dl!{ x = amount * ONE / index ∧ sharesOf[msg.sender] = s0 ∧ s1 = s0 -% x ∧ msg.sender != to →
    [ bool ok = transfer(to, amount); ] sharesOf[msg.sender] = s1 } := by sol_prove
/-- The sender pays `x = toShares(amount)`. -/
theorem transfer_debits : ⊨ᶠ dl!{ x = amount * ONE / index ∧ sharesOf[msg.sender] = s0 ∧ s0 = s1 + x ∧ msg.sender != to →
    [ bool ok = transfer(to, amount); ] sharesOf[msg.sender] = s1 } := fun σ a b c d e h => transfer_debits_wrapped.sound σ a b c d e ⟨h.1, h.2.1, subExact h.2.2.1, h.2.2.2⟩
theorem transfer_credits_wrapped : ⊢ dl!{ x = amount * ONE / index ∧ sharesOf[to] = r0 ∧ r1 = r0 +% x ∧ msg.sender != to →
    [ bool ok = transfer(to, amount); ] sharesOf[to] = r1 } := by sol_prove
/-- The receiver gets them. -/
theorem transfer_credits : ⊨ᶠ dl!{ x = amount * ONE / index ∧ sharesOf[to] = r0 ∧ r1 = r0 + x ∧ msg.sender != to →
    [ bool ok = transfer(to, amount); ] sharesOf[to] = r1 } := fun σ a b c d e h => transfer_credits_wrapped.sound σ a b c d e ⟨h.1, h.2.1, addExact h.2.2.1, h.2.2.2⟩
theorem transfer_self_wrapped : ⊢ dl!{ x = amount * ONE / index ∧ sharesOf[msg.sender] = s0 ∧ s1 = s0 -% x ∧ s2 = s1 +% x →
    [ bool ok = transfer(msg.sender, amount); ] sharesOf[msg.sender] = s2 } := by sol_prove
/-- A transfer to oneself changes nothing: `s2 = s1 + x = s0`. -/
theorem transfer_self : ⊨ᶠ dl!{ x = amount * ONE / index ∧ sharesOf[msg.sender] = s0 ∧ s0 = s1 + x ∧ s2 = s1 + x →
    [ bool ok = transfer(msg.sender, amount); ] sharesOf[msg.sender] = s2 } := fun σ a b c d e h => transfer_self_wrapped.sound σ a b c d e ⟨h.1, h.2.1, subExact h.2.2.1, addExact h.2.2.2⟩
/-- Every other holder, every allowance and every other word is kept. -/
theorem transfer_keeps : ⊢ dl!{ ONE = u ∧ owner = o ∧ pendingOwner = p ∧ paused = false ∧ index = i ∧ totalShares = t0 ∧ allowance[e][d] = l0 ∧ sharesOf[c] = c0 ∧ c != msg.sender ∧ c != to →
    [ bool ok = transfer(to, amount); ] ONE = u ∧ owner = o ∧ pendingOwner = p ∧ paused = false ∧ index = i ∧ totalShares = t0 ∧ allowance[e][d] = l0 ∧ sharesOf[c] = c0 } := by sol_prove
theorem transfer_paused : ⊢ dl!{ paused == true → [ bool ok = transfer(to, amount); ] false } := by sol_prove
theorem transfer_toZero : ⊢ dl!{ to == 0 → [ bool ok = transfer(to, amount); ] false } := by sol_prove
theorem transfer_noIndex : ⊢ dl!{ index == 0 → [ bool ok = transfer(to, amount); ] false } := by sol_prove
theorem transfer_short : ⊢ dl!{ x = amount * ONE / index ∧ sharesOf[msg.sender] < x → [ bool ok = transfer(to, amount); ] false } := by sol_prove
end Solidity.Examples.Stress.RebasingToken
