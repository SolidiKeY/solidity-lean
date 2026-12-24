import Solidity.Examples.Stress.VaultVirtualShares.Contract

/-!
# The vault's slow specifications

The specifications of `Solidity/Examples/Stress/VaultVirtualShares.lean` whose
walks take over ten seconds each, in a module of their own; `constructor_spec` gives
the class invariant `asset != address(this)`, which every `spec!` of the vault assumes.
-/
namespace Solidity.Examples.Stress.VaultVirtualShares.Flows
open scoped Scoped
local instance : InContract := ⟨VaultVirtualSharesTry⟩

/-- `constructor(asset_)`: rejects 0 and itself; guardian, no shares, not paused. -/
theorem constructor_spec : ⊢ spec!{ constructor } := by sol_auto
/-- `transferFrom(from, to, value)`: as `transfer`, and `allowance` may change. -/
theorem transferFrom_spec : ⊢ spec!{ transferFrom } := by sol_prove
/-- `deposit(assets, receiver)`: not paused, not entered, `receiver != 0`, `shares > 0`; the
supply grows by `shares`; only it and the receiver's balance change. -/
theorem deposit_spec : ⊢ spec!{ deposit } := by sol_prove
/-- `mint(shares, receiver)`: as `deposit`. -/
theorem mint_spec : ⊢ spec!{ mint } := by sol_prove
/-- `_mint(to, value)` credits exactly `value` when the old balance is within the
supply, although `balanceOf[to] += value` is unchecked. -/
theorem mint_credit : ⊢ dl!{ b == balanceOf[r] ∧ ts == totalSupply ∧ b <= ts →
    [ _mint(r, a); ] balanceOf[r] == b + a } := by sol_auto

/-! Kernel-only axioms. -/
/-- info: 'Solidity.Examples.Stress.VaultVirtualShares.Flows.deposit_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms deposit_spec

end Solidity.Examples.Stress.VaultVirtualShares.Flows
