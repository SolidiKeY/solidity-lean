import Solidity.Examples.Benchmark.Algorithms.LeafKit
import Solidity.Examples.Stress.VaultVirtualShares.Flows

/-!
# Stress test: an ERC-4626 vault with virtual shares

Source: `VaultVirtualShares/VaultVirtualShares.sol`, read by the solc import
(`VaultVirtualShares/Contract.lean`: why that path, what it refuses). Everything below is
about `VaultVirtualSharesTry.sol`, which differs in the three token calls only.

**Specified and closed by the automation.** Every function but `withdraw` and
`redeem`: the `…_spec` theorems here and in `VaultVirtualShares/Flows.lean` (`_divUp` with a
hand-closed leaf). Reverts: the `…_reverts`, `…_returns`, `…_paused`, `…_reentered` theorems.

**Not here: the contract-wide property** (deposit then redeem never returns more; the
bound on a donation). No formula can state it (blocker 2); its proof on runs is a second part.

**Weaker than a user would write**, by blocker (the sections at the end):
1. an external call as a value is refused (`CallValue`): 14 of the source's 32 functions;
2. a token's answer is any word, so the price of `convertTo*`, `preview*`, `deposit`,
   `mint`, `withdraw`, `redeem` has no clause (`held_word`);
3. `withdraw`, `redeem`: `withdraw_obligation`, `redeem_obligation` are not proved;
4. exact debits and credits of `transfer`, `transferFrom`, `_burn`, unchecked arithmetic
   behind a guard, are not in the clauses (`sub_exact`; `Flows.mint_credit` is the one closed);
5. no floor law (`price_exact`): `_sharesUp`,
   `_assetsUp`, `previewMint`, `previewWithdraw` have no rounding clause;
6. an existential price (`price_exists`);
7. the one-slot frame of `allowance` in `approve`, `transferFrom` (`frame_owner`,
   `frame_spender`): their clause frames the root.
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

/-! ## When a call reverts -/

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

/-! Blockers 4 and 6 on the vault itself: `_burn`'s debit, `convertToShares`'s price. (An
`example` assumes its own formula, `open_`: it proves nothing about it, only that the
tactic does not close it.) -/
example (open_ : ⊢ dl!{ b == balanceOf[o] → [ _burn(o, a); ] balanceOf[o] == b - a }) :
    ⊢ dl!{ b == balanceOf[o] → [ _burn(o, a); ] balanceOf[o] == b - a } := by
  fail_if_success (sol_prove; done)
  exact open_
example (open_ : ⊢ dl!{ asset != this ∧ ts == totalSupply →
      [ uint s = convertToShares(a); ] (∃ uint h; s = a * (ts + 1000) / (h + 1)) }) :
    ⊢ dl!{ asset != this ∧ ts == totalSupply →
      [ uint s = convertToShares(a); ] (∃ uint h; s = a * (ts + 1000) / (h + 1)) } := by
  fail_if_success (sol_prove; done)
  exact open_

end Vault

/-! ## Blockers, each on the smallest contract that shows it

The theorem beside an open `example` is what closes. -/

/-- 1. An external call's result used as a value, refused by the frontend. -/
def CallValue : Contract := contract!{
  uint token;
  function pull(uint v) public {
    if (!IERC20(token).transferFrom(msg.sender, address(this), v)) { revert(); }
  }
}
section
local instance : InContract := ⟨CallValue⟩
/--
error: Solidity elaboration failed: IERC20(token).transferFrom(…): the callee is not a function value
-/
#guard_msgs in #check dl!{ [ pull(v); ] true }
end

/-- The accepted constructs of the vault that the calculus or a closer misses. -/
def Gaps : Contract := contract!{
  uint token;
  mapping(address => mapping(address => uint)) allowance;
  function held() public returns (uint) {
    try IERC20(token).balanceOf(address(this)) returns (uint h) { return h; } catch { revert(); }
  }
  function sub(uint b, uint v) public returns (uint) {
    if (b < v) { revert(); } unchecked { return b - v; }
  }
  function price(uint n, uint d) public returns (uint) { return n / d; }
  function approve(address s, uint v) public { allowance[msg.sender][s] = v; }
}
section
local instance : InContract := ⟨Gaps⟩

/-! 2. Two reports of one token are unrelated words: `h == k` stays open, though a
run answers both from one table (`TTx.ext`). All that is known is that each is a word. -/
example (open_ : ⊢ dl!{ [ uint h = held(); uint k = held(); ] h == k }) :
    ⊢ dl!{ [ uint h = held(); uint k = held(); ] h == k } := by
  fail_if_success (sol_prove; done)
  fail_if_success sol_auto
  exact open_
/-- `h = held()` is a word. -/
theorem held_word : ⊢ dl!{ [ uint h = held(); ] 0 <= h } := by sol_prove

/-! 4. `unchecked { b - v }` behind its guard: `sol_prove` leaves it; `sol_auto` closes it here,
not in the vault's `transfer` and `_burn` (the exact debits). -/
example (open_ : ⊢ dl!{ [ uint r = sub(b, v); ] r == b - v }) :
    ⊢ dl!{ [ uint r = sub(b, v); ] r == b - v } := by
  fail_if_success (sol_prove; done)
  exact open_
/-- `sub(b, v)` is `b - v`. -/
theorem sub_exact : ⊢ dl!{ [ uint r = sub(b, v); ] r == b - v } := by sol_auto

/-! 5. No floor law: `q * d <= n` stays open although `q = n / d` closes. -/
example (open_ : ⊢ dl!{ [ uint q = price(n, d); ] q * d <= n }) :
    ⊢ dl!{ [ uint q = price(n, d); ] q * d <= n } := by
  fail_if_success sol_auto
  exact open_
/-- `price(n, d)` is `n / d`. -/
theorem price_exact : ⊢ dl!{ [ uint q = price(n, d); ] q = n / d } := by sol_prove

/-! 6. An existential price ("at some reported balance"): `sol_prove` offers no witness. -/
example (open_ : ⊢ dl!{ [ uint q = price(n, d); ] (∃ uint h; q = n / h) }) :
    ⊢ dl!{ [ uint q = price(n, d); ] (∃ uint h; q = n / h) } := by
  fail_if_success (sol_prove; done)
  exact open_
/-- `sol_auto` does, here; not on the vault's `convertToShares`. -/
theorem price_exists : ⊢ dl!{ [ uint q = price(n, d); ] (∃ uint h; q = n / h) } := by sol_auto

/-! 7. The frame of a nested mapping's one slot, excluded by a pair of keys (`sol_auto`
fails on it too). Excluding either key alone closes. -/
example (open_ : ⊢ dl!{ a == allowance[o][p] ∧ ¬(o = msg.sender ∧ p = s) →
    [ approve(s, v); ] allowance[o][p] == a }) :
    ⊢ dl!{ a == allowance[o][p] ∧ ¬(o = msg.sender ∧ p = s) →
    [ approve(s, v); ] allowance[o][p] == a } := by
  fail_if_success (sol_prove; done)
  exact open_
/-- `approve` by another owner. -/
theorem frame_owner : ⊢ dl!{ a == allowance[o][p] ∧ ¬(o = msg.sender) →
    [ approve(s, v); ] allowance[o][p] == a } := by sol_prove
/-- `approve` of another spender. -/
theorem frame_spender : ⊢ dl!{ a == allowance[o][p] ∧ ¬(p = s) →
    [ approve(s, v); ] allowance[o][p] == a } := by sol_prove
end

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
