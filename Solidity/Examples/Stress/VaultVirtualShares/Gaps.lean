import Solidity.Examples.Stress.VaultVirtualShares.Contract

/-!
# The vault's blockers, each on the smallest contract that shows it

The numbers are those of `Solidity/Examples/Stress/VaultVirtualShares.lean`. An `example`
assumes its own formula, `open_`: it proves nothing about it, only that the tactic does not
close it; a pinned error proves nothing either. The theorem beside it is what closes. Blocker 3 (`withdraw_obligation`,
`redeem_obligation`: out of memory) has no example here.
-/
namespace Solidity.Examples.Stress.VaultVirtualShares.Gaps
open scoped Scoped

/-- 1. An external call's result used as a value, refused by the frontend. -/
def CallValue : Contract := contract!{
  uint token;
  function held() public returns (uint) { return IERC20(token).balanceOf(address(this)); }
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
/-- error: Solidity elaboration failed: IERC20 is not a function declared before this one -/
#guard_msgs in #check dl!{ [ uint h = held(); ] true }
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
  exact open_
example (open_ : ⊢ dl!{ [ uint h = held(); uint k = held(); ] h == k }) :
    ⊢ dl!{ [ uint h = held(); uint k = held(); ] h == k } := by
  fail_if_success sol_auto
  exact open_
/-- `h = held()` is a word. -/
theorem held_word : ⊢ dl!{ [ uint h = held(); ] 0 <= h } := by sol_prove

/-! 4. `unchecked { b - v }` behind its guard: `sol_prove` leaves it; `sol_auto` closes it here,
not in the vault's `_burn` (below). -/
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
/-- `sol_auto` does, here. -/
theorem price_exists : ⊢ dl!{ [ uint q = price(n, d); ] (∃ uint h; q = n / h) } := by sol_auto

/-! 7. The frame of a nested mapping's one slot, excluded by a pair of keys (not by
`sol_auto` either). Excluding either key alone closes. -/
/--
error: sol_auto: no tactic closes leaf1:
  dl{ ∀ uint v, ∀ uint s, ∀ uint p, ∀ uint o, ∀ uint a, a = find(storage, allowance[o][p]) ∧ ¬(o = msg.sender ∧ p = s),
    { se1 := s }, { se2 := v }, { se3 := se2 }, { sp3 := allowance[msg.sender] }, { ie3 := se1 },
    { storage := save(storage, sp3[ie3], se3) } ⟹ find(storage, allowance[o][p]) = a }
-/
#guard_msgs in
example : ⊢ dl!{ a == allowance[o][p] ∧ ¬(o = msg.sender ∧ p = s) →
    [ approve(s, v); ] allowance[o][p] == a } := by sol_auto
/-- `approve` by another owner. -/
theorem frame_owner : ⊢ dl!{ a == allowance[o][p] ∧ ¬(o = msg.sender) →
    [ approve(s, v); ] allowance[o][p] == a } := by sol_prove
/-- `approve` of another spender. -/
theorem frame_spender : ⊢ dl!{ a == allowance[o][p] ∧ ¬(p = s) →
    [ approve(s, v); ] allowance[o][p] == a } := by sol_prove

/-! 8. A `try` under `⟨ … ⟩` closes to `false` (`tryCallDiamond`): no formula says that a
call returns. `held_word` is what is left, under the box. -/
example (open_ : ⊢ dl!{ ⟨ uint h = held(); ⟩ true }) : ⊢ dl!{ ⟨ uint h = held(); ⟩ true } := by
  fail_if_success (sol_prove; done)
  exact open_
example (open_ : ⊢ dl!{ ⟨ uint h = held(); ⟩ true }) : ⊢ dl!{ ⟨ uint h = held(); ⟩ true } := by
  fail_if_success sol_auto
  exact open_
end

/-! 4 and 6 on the vault itself: `_burn`'s debit, `convertToShares`'s price. -/
section
local instance : InContract := ⟨VaultVirtualSharesTry⟩
example (open_ : ⊢ dl!{ b == balanceOf[o] → [ _burn(o, a); ] balanceOf[o] == b - a }) :
    ⊢ dl!{ b == balanceOf[o] → [ _burn(o, a); ] balanceOf[o] == b - a } := by
  fail_if_success (sol_prove; done)
  exact open_
/--
error: sol_auto: no tactic closes leaf1:
  dl{ ∀ uint a, ∀ uint o, ∀ uint b, b = find(storage, balanceOf[o]), { se1 := o }, { se2 := a },
    { se3 := find(storage, balanceOf[se1]) }, { se7 := se3 < se2 }, se7 = false, { se8 := se3 -% se2 },
    { storage := save(storage, balanceOf[se1], se8) }, { se10 := find(storage, totalSupply) }, { se9 := se10 -% se2 },
    { storage := save(storage, totalSupply, se9) } ⟹ find(storage, balanceOf[o]) = b - a }
-/
#guard_msgs in
example : ⊢ dl!{ b == balanceOf[o] → [ _burn(o, a); ] balanceOf[o] == b - a } := by sol_auto
example (open_ : ⊢ dl!{ asset != this ∧ ts == totalSupply →
      [ uint s = convertToShares(a); ] (∃ uint h; s = a * (ts + 1000) / (h + 1)) }) :
    ⊢ dl!{ asset != this ∧ ts == totalSupply →
      [ uint s = convertToShares(a); ] (∃ uint h; s = a * (ts + 1000) / (h + 1)) } := by
  fail_if_success (sol_prove; done)
  exact open_
end

end Solidity.Examples.Stress.VaultVirtualShares.Gaps
