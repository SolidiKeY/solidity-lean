import Solidity.Examples.Stress.RebasingToken.Contract

/-!
# RebasingToken: `transferShares`, `mint` and `burnShares`

`sol_prove` leaves the exact effect of an `unchecked` write open (`Stress/RebasingToken.lean`),
but proves the wrapping one (`*_wrapped`). `subExact` and `addExact` turn that into the exact
effect wherever the sum fits in a word: `s0 = s1 + x` says that `x` shares were held, `r1 = r0 + x`
that the credit does not overflow. Both are premises here, about the state before the call.
`[ call ] false` says that the call reverts. The `*_keeps` theorems leave out `name`, `symbol` and
`decimals`, constants that no function may assign; a paused contract reverts, so they say `paused = false`.
-/
namespace Solidity.Examples.Stress.RebasingToken
open scoped Scoped
/-! ## `transferShares` -/
theorem transferShares_true : ⊢ dl!{ [ bool ok = transferShares(to, shares); ] ok == true } := by sol_prove
theorem transferShares_debits_wrapped : ⊢ dl!{ sharesOf[msg.sender] = s0 ∧ s1 = s0 -% shares ∧ msg.sender != to →
    [ bool ok = transferShares(to, shares); ] sharesOf[msg.sender] = s1 } := by sol_prove
/-- The sender pays `shares`. -/
theorem transferShares_debits : ⊨ᶠ dl!{ sharesOf[msg.sender] = s0 ∧ s0 = s1 + shares ∧ msg.sender != to →
    [ bool ok = transferShares(to, shares); ] sharesOf[msg.sender] = s1 } := fun σ a b c d h => transferShares_debits_wrapped.sound σ a b c d ⟨h.1, subExact h.2.1, h.2.2⟩
theorem transferShares_credits_wrapped : ⊢ dl!{ sharesOf[to] = r0 ∧ r1 = r0 +% shares ∧ msg.sender != to →
    [ bool ok = transferShares(to, shares); ] sharesOf[to] = r1 } := by sol_prove
/-- The receiver gets `shares`. -/
theorem transferShares_credits : ⊨ᶠ dl!{ sharesOf[to] = r0 ∧ r1 = r0 + shares ∧ msg.sender != to →
    [ bool ok = transferShares(to, shares); ] sharesOf[to] = r1 } := fun σ a b c d h => transferShares_credits_wrapped.sound σ a b c d ⟨h.1, addExact h.2.1, h.2.2⟩
theorem transferShares_self_wrapped : ⊢ dl!{ sharesOf[msg.sender] = s0 ∧ s1 = s0 -% shares ∧ s2 = s1 +% shares →
    [ bool ok = transferShares(msg.sender, shares); ] sharesOf[msg.sender] = s2 } := by sol_prove
/-- A transfer to oneself changes nothing: `s2 = s1 + shares = s0`. -/
theorem transferShares_self : ⊨ᶠ dl!{ sharesOf[msg.sender] = s0 ∧ s0 = s1 + shares ∧ s2 = s1 + shares →
    [ bool ok = transferShares(msg.sender, shares); ] sharesOf[msg.sender] = s2 } := fun σ a b c d h => transferShares_self_wrapped.sound σ a b c d ⟨h.1, subExact h.2.1, addExact h.2.2⟩
/-- Every other holder, every allowance and every other word is kept. -/
theorem transferShares_keeps : ⊢ dl!{ ONE = u ∧ owner = o ∧ pendingOwner = p ∧ paused = false ∧ index = i ∧ totalShares = t0 ∧ allowance[e][d] = l0 ∧ sharesOf[c] = c0 ∧ c != msg.sender ∧ c != to →
    [ bool ok = transferShares(to, shares); ] ONE = u ∧ owner = o ∧ pendingOwner = p ∧ paused = false ∧ index = i ∧ totalShares = t0 ∧ allowance[e][d] = l0 ∧ sharesOf[c] = c0 } := by sol_prove
theorem transferShares_paused : ⊢ dl!{ paused == true → [ bool ok = transferShares(to, shares); ] false } := by sol_prove
theorem transferShares_toZero : ⊢ dl!{ to == 0 → [ bool ok = transferShares(to, shares); ] false } := by sol_prove
theorem transferShares_short : ⊢ dl!{ sharesOf[msg.sender] < shares → [ bool ok = transferShares(to, shares); ] false } := by sol_prove
/-! ## `mint` -/
/-- It mints, and returns, the shares `toShares(amount)`. -/
theorem mint_returns : ⊢ dl!{ x = amount * ONE / index → [ uint256 r = mint(to, amount); ] r = x } := by sol_prove
/-- The checked counter grows by them. -/
theorem mint_total : ⊢ dl!{ x = amount * ONE / index ∧ totalShares = t0 ∧ t1 = t0 + x → [ uint256 r = mint(to, amount); ] totalShares = t1 } := by sol_prove
theorem mint_credits_wrapped : ⊢ dl!{ x = amount * ONE / index ∧ sharesOf[to] = r0 ∧ r1 = r0 +% x → [ uint256 r = mint(to, amount); ] sharesOf[to] = r1 } := by sol_prove
/-- So does the receiver. -/
theorem mint_credits : ⊨ᶠ dl!{ x = amount * ONE / index ∧ sharesOf[to] = r0 ∧ r1 = r0 + x →
    [ uint256 r = mint(to, amount); ] sharesOf[to] = r1 } := fun σ a b c d e h => mint_credits_wrapped.sound σ a b c d e ⟨h.1, h.2.1, addExact h.2.2⟩
/-- Every other holder, every allowance and every other word is kept. -/
theorem mint_keeps : ⊢ dl!{ ONE = u ∧ owner = o ∧ pendingOwner = p ∧ paused = false ∧ index = i ∧ allowance[e][d] = l0 ∧ sharesOf[c] = c0 ∧ c != to →
    [ uint256 r = mint(to, amount); ] ONE = u ∧ owner = o ∧ pendingOwner = p ∧ paused = false ∧ index = i ∧ allowance[e][d] = l0 ∧ sharesOf[c] = c0 } := by sol_prove
theorem mint_notOwner : ⊢ dl!{ msg.sender != owner → [ uint256 r = mint(to, amount); ] false } := by sol_prove
theorem mint_paused : ⊢ dl!{ paused == true → [ uint256 r = mint(to, amount); ] false } := by sol_prove
theorem mint_noIndex : ⊢ dl!{ index == 0 → [ uint256 r = mint(to, amount); ] false } := by sol_prove
theorem mint_toZero : ⊢ dl!{ to == 0 → [ uint256 r = mint(to, amount); ] false } := by sol_prove
/-! ## `burnShares` -/
theorem burnShares_debits_wrapped : ⊢ dl!{ sharesOf[msg.sender] = s0 ∧ s1 = s0 -% shares → [ burnShares(shares); ] sharesOf[msg.sender] = s1 } := by sol_prove
/-- The caller loses `shares`. -/
theorem burnShares_debits : ⊨ᶠ dl!{ sharesOf[msg.sender] = s0 ∧ s0 = s1 + shares →
    [ burnShares(shares); ] sharesOf[msg.sender] = s1 } := fun σ a b c h => burnShares_debits_wrapped.sound σ a b c ⟨h.1, subExact h.2⟩
theorem burnShares_total_wrapped : ⊢ dl!{ totalShares = t0 ∧ t1 = t0 -% shares → [ burnShares(shares); ] totalShares = t1 } := by sol_prove
/-- The counter falls by them; that it holds at least `shares` is a premise here. -/
theorem burnShares_total : ⊨ᶠ dl!{ totalShares = t0 ∧ t0 = t1 + shares →
    [ burnShares(shares); ] totalShares = t1 } := fun σ a b c h => burnShares_total_wrapped.sound σ a b c ⟨h.1, subExact h.2⟩
/-- Every other holder, every allowance and every other word is kept. -/
theorem burnShares_keeps : ⊢ dl!{ ONE = u ∧ owner = o ∧ pendingOwner = p ∧ paused = false ∧ index = i ∧ allowance[e][d] = l0 ∧ sharesOf[c] = c0 ∧ c != msg.sender →
    [ burnShares(shares); ] ONE = u ∧ owner = o ∧ pendingOwner = p ∧ paused = false ∧ index = i ∧ allowance[e][d] = l0 ∧ sharesOf[c] = c0 } := by sol_prove
theorem burnShares_paused : ⊢ dl!{ paused == true → [ burnShares(shares); ] false } := by sol_prove
theorem burnShares_short : ⊢ dl!{ sharesOf[msg.sender] < shares → [ burnShares(shares); ] false } := by sol_prove
end Solidity.Examples.Stress.RebasingToken
