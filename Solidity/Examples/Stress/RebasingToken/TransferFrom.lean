import Solidity.Examples.Stress.RebasingToken.Contract

/-!
# RebasingToken: `transferFrom`, the shares

Two cases, since the allowance write runs only for an allowance below `2^256 - 1`.
The premises on the sums are those of `Shares.lean`.
-/
namespace Solidity.Examples.Stress.RebasingToken
open scoped Scoped
theorem transferFrom_debits_max_wrapped : ⊢ dl!{ allowance[holder][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[holder] = s0 ∧ s1 = s0 -% x ∧ holder != to →
    [ bool ok = transferFrom(holder, to, amount); ] sharesOf[holder] = s1 } := by sol_prove
/-- The holder pays `x = toShares(amount)` (max allowance). -/
theorem transferFrom_debits_max : ⊨ᶠ dl!{ allowance[holder][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[holder] = s0 ∧ s0 = s1 + x ∧ holder != to →
    [ bool ok = transferFrom(holder, to, amount); ] sharesOf[holder] = s1 } := fun σ a b c d e f h => transferFrom_debits_max_wrapped.sound σ a b c d e f ⟨h.1, h.2.1, h.2.2.1, subExact h.2.2.2.1, h.2.2.2.2⟩
theorem transferFrom_credits_max_wrapped : ⊢ dl!{ allowance[holder][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[to] = r0 ∧ r1 = r0 +% x ∧ holder != to →
    [ bool ok = transferFrom(holder, to, amount); ] sharesOf[to] = r1 } := by sol_prove
/-- The receiver gets them (max allowance). -/
theorem transferFrom_credits_max : ⊨ᶠ dl!{ allowance[holder][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[to] = r0 ∧ r1 = r0 + x ∧ holder != to →
    [ bool ok = transferFrom(holder, to, amount); ] sharesOf[to] = r1 } := fun σ a b c d e f h => transferFrom_credits_max_wrapped.sound σ a b c d e f ⟨h.1, h.2.1, h.2.2.1, addExact h.2.2.2.1, h.2.2.2.2⟩
theorem transferFrom_self_max_wrapped : ⊢ dl!{ allowance[holder][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[holder] = s0 ∧ s1 = s0 -% x ∧ s2 = s1 +% x →
    [ bool ok = transferFrom(holder, holder, amount); ] sharesOf[holder] = s2 } := by sol_prove
/-- A transfer to oneself changes nothing: `s2 = s1 + x = s0`. -/
theorem transferFrom_self_max : ⊨ᶠ dl!{ allowance[holder][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[holder] = s0 ∧ s0 = s1 + x ∧ s2 = s1 + x →
    [ bool ok = transferFrom(holder, holder, amount); ] sharesOf[holder] = s2 } := fun σ a b c d e f h => transferFrom_self_max_wrapped.sound σ a b c d e f ⟨h.1, h.2.1, h.2.2.1, subExact h.2.2.2.1, addExact h.2.2.2.2⟩
theorem transferFrom_debits_finite_wrapped : ⊢ dl!{ allowance[holder][msg.sender] != 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[holder] = s0 ∧ s1 = s0 -% x ∧ holder != to →
    [ bool ok = transferFrom(holder, to, amount); ] sharesOf[holder] = s1 } := by sol_prove
/-- The holder pays `x = toShares(amount)` (finite allowance). -/
theorem transferFrom_debits_finite : ⊨ᶠ dl!{ allowance[holder][msg.sender] != 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[holder] = s0 ∧ s0 = s1 + x ∧ holder != to →
    [ bool ok = transferFrom(holder, to, amount); ] sharesOf[holder] = s1 } := fun σ a b c d e f h => transferFrom_debits_finite_wrapped.sound σ a b c d e f ⟨h.1, h.2.1, h.2.2.1, subExact h.2.2.2.1, h.2.2.2.2⟩
theorem transferFrom_credits_finite_wrapped : ⊢ dl!{ allowance[holder][msg.sender] != 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[to] = r0 ∧ r1 = r0 +% x ∧ holder != to →
    [ bool ok = transferFrom(holder, to, amount); ] sharesOf[to] = r1 } := by sol_prove
/-- The receiver gets them (finite allowance). -/
theorem transferFrom_credits_finite : ⊨ᶠ dl!{ allowance[holder][msg.sender] != 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[to] = r0 ∧ r1 = r0 + x ∧ holder != to →
    [ bool ok = transferFrom(holder, to, amount); ] sharesOf[to] = r1 } := fun σ a b c d e f h => transferFrom_credits_finite_wrapped.sound σ a b c d e f ⟨h.1, h.2.1, h.2.2.1, addExact h.2.2.2.1, h.2.2.2.2⟩
theorem transferFrom_self_finite_wrapped : ⊢ dl!{ allowance[holder][msg.sender] != 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[holder] = s0 ∧ s1 = s0 -% x ∧ s2 = s1 +% x →
    [ bool ok = transferFrom(holder, holder, amount); ] sharesOf[holder] = s2 } := by sol_prove
/-- A transfer to oneself changes nothing: `s2 = s1 + x = s0`. -/
theorem transferFrom_self_finite : ⊨ᶠ dl!{ allowance[holder][msg.sender] != 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧ x = amount * ONE / index ∧ sharesOf[holder] = s0 ∧ s0 = s1 + x ∧ s2 = s1 + x →
    [ bool ok = transferFrom(holder, holder, amount); ] sharesOf[holder] = s2 } := fun σ a b c d e f h => transferFrom_self_finite_wrapped.sound σ a b c d e f ⟨h.1, h.2.1, h.2.2.1, subExact h.2.2.2.1, addExact h.2.2.2.2⟩
/-- Every other holder keeps the shares. -/
theorem transferFrom_others : ⊢ dl!{ sharesOf[c] = c0 ∧ c != holder ∧ c != to → [ bool ok = transferFrom(holder, to, amount); ] sharesOf[c] = c0 } := by sol_prove
end Solidity.Examples.Stress.RebasingToken
