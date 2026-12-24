import Solidity.Examples.Benchmark.Algorithms.LeafKit
import Solidity.Examples.Stress.VaultVirtualShares.Flows
import Solidity.Examples.Stress.VaultVirtualShares.Gaps
import Solidity.Examples.Stress.VaultVirtualShares.Reverts

/-!
# Stress test: an ERC-4626 vault with virtual shares

Source: `VaultVirtualShares/VaultVirtualShares.sol`, read by the solc import
(`VaultVirtualShares/Contract.lean`: why that path, what it refuses). Everything below is
about `VaultVirtualSharesTry.sol`, which differs in the three token calls only.

**What a token call means here.** Every theorem reads it as leaving the vault's storage
unchanged (`tryCallNoCallbackBox`): nothing is proved for a token that calls back, and
`transfer`, `transferFrom`, `approve` are not `nonReentrant`. `deposit_reentered` and
`redeem_reentered` only show that the flag reverts. Every `spec!` also assumes the class
invariant `asset != address(this)`, which `Flows.constructor_spec` establishes.

**Specified and proved.** The constructor, every external and public function but
`withdraw` and `redeem`, and `_sharesDown`, `_assetsDown`, `_divUp`: the `…_spec` theorems here
and in `VaultVirtualShares/Flows.lean` (`divUp_spec` with a hand-closed leaf). Reverts:
`VaultVirtualShares/Reverts.lean`. No `spec!` for `_sharesUp`, `_assetsUp`,
`_transfer`, `_spendAllowance`, `_mint`, `_burn`, `_pull`, `_push`; `Flows.mint_credit`,
`burn_others` and `burn_reverts` are about two of them.

**Not here: the contract-wide property** (deposit then redeem never returns more; the
bound on a donation). Over `deposit` and `redeem` the two balance reports are unrelated in
the calculus (blocker 2); a proof on runs is a second part.

**Weaker than a user would write**, by blocker (shown in
`VaultVirtualShares/Gaps.lean`):
1. an external call as a value is refused (`CallValue`): 14 of the source's 32 functions;
2. a token's answer is any word, so the price of `convertTo*`, `preview*`, `deposit`,
   `mint`, `withdraw`, `redeem` has no clause (`held_word`). That a call was made is not in
   the state either: no clause says that `deposit` pulls or `redeem` pays;
3. `withdraw`, `redeem`: `withdraw_obligation`, `redeem_obligation` are not proved (the walk
   runs out of memory); only when `redeem` reverts (`redeem_reverts_allowance`,
   `redeem_reverts_balance`);
4. unchecked arithmetic behind a guard: the exact debits and credits of `transfer`,
   `transferFrom`, `_burn` and the receiver's credit in `deposit`, `mint` have no clause
   (`sub_exact`; `Flows.mint_credit` is the one closed);
5. no floor law (`price_exact`): `_sharesUp`, `_assetsUp`, `previewMint`, `previewWithdraw`
   have no rounding clause;
6. an existential price (`price_exists`);
7. the one-slot frame of `allowance` in `approve`, `transferFrom` (`frame_owner`,
   `frame_spender`): their clause frames the root;
8. a `try` never closes under `⟨ … ⟩`, so no function calling the token is shown to return
   (`…_returns` covers `setPaused`, `setGuardian`, `approve`).

Logs are not modelled: no theorem is about an event. The source fixes `decimals` for an
18-decimal asset and credits the requested amount, so a token taking a fee is outside it.
-/
namespace Solidity.Examples.Stress.VaultVirtualShares.Specs
open scoped Scoped

section Vault
local instance : InContract := ⟨VaultVirtualSharesTry⟩

/-! ## The functions' specifications

Each is the `@custom:key` clauses of the source: under the box, what holds when
the call returns; `assignable` is the frame. -/

/-- `setPaused(paused_)`: only the guardian. -/
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove
/-- `setGuardian(next)`: only the guardian, never to 0. -/
theorem setGuardian_spec : ⊢ spec!{ setGuardian } := by sol_prove
/-- `approve(spender, value)`: the slot; frame: the root `allowance` (blocker 7). -/
theorem approve_spec : ⊢ spec!{ approve } := by sol_prove
/-- `transfer(to, value)`: `true`, `to != 0`, only the two balances may change. -/
theorem transfer_spec : ⊢ spec!{ transfer } := by sol_prove
/-- `totalAssets()` changes nothing. -/
theorem totalAssets_spec : ⊢ spec!{ totalAssets } := by sol_prove
/-- `convertToShares(assets)` changes nothing. -/
theorem convertToShares_spec : ⊢ spec!{ convertToShares } := by sol_prove
/-- `convertToAssets(shares)` changes nothing. -/
theorem convertToAssets_spec : ⊢ spec!{ convertToAssets } := by sol_prove
/-- `maxDeposit(_)`: 0 when paused, else unlimited. -/
theorem maxDeposit_spec : ⊢ spec!{ maxDeposit } := by sol_prove
/-- `maxMint(_)`: 0 when paused, else unlimited. -/
theorem maxMint_spec : ⊢ spec!{ maxMint } := by sol_prove
/-- `maxWithdraw(owner)`: 0 when paused; changes nothing. -/
theorem maxWithdraw_spec : ⊢ spec!{ maxWithdraw } := by sol_prove
/-- `maxRedeem(owner)`: 0 when paused, else the owner's shares. -/
theorem maxRedeem_spec : ⊢ spec!{ maxRedeem } := by sol_prove
/-- `previewDeposit(assets)` changes nothing. -/
theorem previewDeposit_spec : ⊢ spec!{ previewDeposit } := by sol_prove
/-- `previewMint(shares)` changes nothing. -/
theorem previewMint_spec : ⊢ spec!{ previewMint } := by sol_prove
/-- `previewWithdraw(assets)` changes nothing. -/
theorem previewWithdraw_spec : ⊢ spec!{ previewWithdraw } := by sol_prove
/-- `previewRedeem(shares)` changes nothing. -/
theorem previewRedeem_spec : ⊢ spec!{ previewRedeem } := by sol_prove
/-- UNKNOWN: `withdraw(assets, receiver, owner)`. The walk runs out of memory. -/
def withdraw_obligation := spec!{ withdraw }
/-- UNKNOWN: `redeem(shares, receiver, owner)`. As `withdraw`. -/
def redeem_obligation := spec!{ redeem }
/-- `_sharesDown`: `assets * (supply + 1000) / (held + 1)`, rounded down. -/
theorem sharesDown_spec : ⊢ spec!{ _sharesDown } := by sol_prove
/-- `_assetsDown`: `shares * (held + 1) / (supply + 1000)`, rounded down. -/
theorem assetsDown_spec : ⊢ spec!{ _assetsDown } := by sol_prove

/-- `n / d + 1` fits when `n % d != 0`. -/
private theorem up_fits {n d : Int} (hn : n < 115792089237316195423570985008687907853269984665640564039457584007913129639936) (h0 : 0 ≤ n) (hd : 0 ≤ d) (hz : ¬ d = 0) (hr : ¬ n.tmod d = 0) :
    n.tdiv d + 1 < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  have e := Int.mul_tdiv_add_tmod n d
  have r := Int.tmod_nonneg d h0
  have q := Int.tdiv_nonneg h0 hd
  have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) q
  omega
/-- The leaf of `_divUp`. -/
private theorem up_spec {n d q : Int} {hq : PrimTy.uint.inRange q = true} {hp : PrimTy.uint.inRange (n.tdiv d) = true} (h0 : 0 ≤ n)
    (hn : n < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (hd : 0 ≤ d) (hz : ¬ d = 0)
    (e : (bif !decide (n.tmod d = 0) then
      if 0 ≤ (n.tdiv d + 1) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 ∧
        (n.tdiv d + 1) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 <
          115792089237316195423570985008687907853269984665640564039457584007913129639936
      then some (CloseS.uintOf ((n.tdiv d + 1) %
        115792089237316195423570985008687907853269984665640564039457584007913129639936)) else none
      else some ⟨n.tdiv d, hp⟩) = some ⟨q, hq⟩) :
    0 < d ∧ (n.tmod d = 0 → q = n.tdiv d) ∧ (¬ n.tmod d = 0 →
      (0 ≤ n.tdiv d + 1 → n.tdiv d + 1 < 115792089237316195423570985008687907853269984665640564039457584007913129639936 →
        q = n.tdiv d + 1) ∧
      ((0 ≤ n.tdiv d + 1 → ¬ n.tdiv d + 1 <
        115792089237316195423570985008687907853269984665640564039457584007913129639936) → False)) := by
  have q0 := Int.tdiv_nonneg h0 hd
  refine ⟨by omega, fun r => ?_, fun r => ?_⟩
  · simp only [r, decide_true, Bool.not_true, cond_false, Option.some.injEq] at e
    exact (congrArg Subtype.val e).symm
  · have fits := up_fits hn h0 hd hz r
    simp only [r, decide_false, Bool.not_false, cond_true] at e
    rw [Int.emod_eq_of_lt (by omega) (by omega), if_pos ⟨by omega, by omega⟩, Option.some.injEq] at e
    refine ⟨fun _ _ => ?_, fun h => h (by omega) (by omega)⟩
    have e := congrArg Subtype.val e
    exact e.symm.trans (CloseS.uintOf_val ⟨by omega, fits⟩)
/-- `_divUp(n, d)`: `n / d` rounded up. The automation leaves one leaf, closed by hand:
the unchecked `q += 1` cannot wrap. -/
theorem divUp_spec : ⊢ spec!{ _divUp } := by
  sol_prove
  all_goals (sol_leaf; algo_leaf)
  apply up_spec <;> assumption


/-- `transfer(t, v)` keeps the supply. -/
theorem transfer_supply : ⊢ dl!{ ts == totalSupply →
    [ bool ok = transfer(t, v); ] totalSupply == ts } := by sol_prove
/-- `transfer(t, v)` keeps every other holder's shares. -/
theorem transfer_others : ⊢ dl!{ b == balanceOf[o] ∧ ¬(o = msg.sender) ∧ ¬(o = t) →
    [ bool ok = transfer(t, v); ] balanceOf[o] == b } := by sol_prove
/-- `_burn(o, a)`, the state change of `withdraw` and `redeem`, keeps other holders' shares. -/
theorem burn_others : ⊢ dl!{ b == balanceOf[x] ∧ ¬(x = o) →
    [ _burn(o, a); ] balanceOf[x] == b } := by sol_prove
/-- `_burn(o, a)` beyond the balance reverts. -/
theorem burn_reverts : ⊢ dl!{ balanceOf[o] < a → [ _burn(o, a); ] false } := by sol_prove

end Vault

/-! Kernel-only axioms. -/
/-- info: 'Solidity.Examples.Stress.VaultVirtualShares.Specs.divUp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms divUp_spec
/-- info: 'Solidity.Examples.Stress.VaultVirtualShares.Specs.transfer_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms transfer_spec

end Solidity.Examples.Stress.VaultVirtualShares.Specs
