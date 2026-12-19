import Solidity.Examples.Benchmark.Coin
import Solidity.Examples.Benchmark.Counter
import Solidity.Examples.Benchmark.ERC20
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of benchmark functions that revert on bad input

`Counter.dec` (`count -= 1;`) reverts at `count == 0`; ERC20's `_burn`
(`balanceOf[holder] -= amount; totalSupply -= amount;`) where the balance or
the supply is short; `Coin.mint` (`require(msg.sender == minter);
balances[receiver] += amount;`) where the caller is not the minter or the
balance overflows.  Each total specification says: where `requires` holds the
call returns with `ensures` and the frame, otherwise it reverts.  A caller of
`dec()` proves the call returns (`decReturns`, the diamond rule) and, at the
box, owes no `requires` (`decBox`).

`AlwaysReverts`: `dec()` with its body replaced by `revert();` meets `dec`'s
box contract, proved by the strategy as for the real body (`box_spec`), but
not its total specification (`not_total`): where `count >= 1` (reached by
`bump`) the body reverts instead of returning.
-/

namespace Solidity.Examples.TotalSpecs.Benchmarks

open scoped Scoped

namespace Counter

open Solidity.Examples.Benchmark.Counter
local instance : InContract := ⟨Counter⟩

def decCall : Fml Counter [] := dl!{ [ dec(); ] true }

/-- `requires count >= 1; ensures count == \old(count) - 1;` as normal
behavior, a revert otherwise, of `function dec() { count -= 1; }`, for a
call in any context `Γ`. -/
theorem dec_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 decCall)
      cdlIn![]{ count >= 1 }
      cdlIn![old, oldNet]{ find(storage, count) = find(old, count) - 1 }
      cdlIn![old, oldNet]{ true } := by
  refine TotalSpec.ofValid' (args := Args.nil (Γ := Γ)) ?_ ?_ <;> (sol_symex; sol_close)

/-- `count == 3 → ⟨ dec(); ⟩ count == 2`: the call returns, by
`dec_total` at the diamond. -/
theorem decReturns : ⊨ᶠ dl!{ count == 3 → ⟨ dec(); ⟩ count == 2 } := by
  total_contract .nonpayable dec_total
  all_goals (sol_symex; sol_close)

/-- `c == count → [ dec(); ] count == c - 1`, by `dec_total` at the box:
no `requires` owed, since `dec()` reverts where it fails. -/
theorem decBox : ⊨ᶠ dl!{ c == count → [ dec(); ] count == c - 1 } := by
  total_contract_box .nonpayable dec_total
  all_goals (sol_symex; sol_close)

end Counter

namespace ERC20

open Solidity.Examples.Benchmark.ERC20
local instance : InContract := ⟨ERC20⟩

def burnCall : Fml ERC20 [] := dl!{ [ _burn(h, amount); ] true }

/-- `requires amount <= balanceOf[holder] && amount <= totalSupply;
ensures balanceOf[holder] == \old(balanceOf[holder]) - amount &&
totalSupply == \old(totalSupply) - amount; assignable balanceOf[holder],
totalSupply;`, a revert otherwise. -/
theorem burn_total :
    TotalSpec (call_part% 1 burnCall) (call_part% 2 burnCall)
      cdlIn![uint se1, uint se2]{ se2 <= balanceOf[se1] ∧ se2 <= totalSupply }
      cdlIn![uint se1, uint se2, old, oldNet]{
        find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) - se2 ∧
          find(storage, totalSupply) = find(old, totalSupply) - se2 }
      cdlIn![uint se1, uint se2, old, oldNet]{
        (∀ uint k; (k != se1 → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
          (∀ uint k; ∀ uint j; find(storage, allowance[k][j]) = find(old, allowance[k][j])) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 burnCall) ?_ ?_ <;> (sol_symex; sol_close)

end ERC20

namespace Coin

open Solidity.Examples.Benchmark.Coin
local instance : InContract := ⟨Coin⟩

def mintCall : Fml Coin [] := dl!{ [ mint(r, amount); ] true }

/-- `requires msg.sender == minter && balances[receiver] + amount <=
type(uint).max; ensures balances[receiver] == \old(balances[receiver]) +
amount; assignable balances[receiver];`, a revert otherwise. -/
theorem mint_total :
    TotalSpec (call_part% 1 mintCall) (call_part% 2 mintCall)
      cdlIn![uint se1, uint se2]{
        msg.sender == minter ∧
          balances[se1] + se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint se1, uint se2, old, oldNet]{
        find(storage, balances[se1]) = find(old, balances[se1]) + se2 }
      cdlIn![uint se1, uint se2, old, oldNet]{
        find(storage, minter) = find(old, minter) ∧
          (∀ uint k; (k != se1 → find(storage, balances[k]) = find(old, balances[k]))) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 mintCall) ?_ ?_ <;> (sol_symex; sol_close)

end Coin

namespace AlwaysReverts

/-- `Counter` with `dec()`'s body replaced by `revert();`. -/
def RevCounter : Contract := contract!{
  uint256 count;
  function dec() { revert(); }
}

local instance : InContract := ⟨RevCounter⟩

def decCall : Fml RevCounter [] := dl!{ [ dec(); ] true }

/-- `revert();` meets `dec`'s box contract. -/
theorem box_spec :
    FunContract (call_part% 1 decCall) (call_part% 2 decCall) cdlIn![]{ count >= 1 }
      (.and cdlIn![old, oldNet]{ find(storage, count) = find(old, count) - 1 }
        cdlIn![old, oldNet]{ true }) .box := by
  refine FunContract.ofValid' (args := call_part% 0 decCall) ?_
  sol_symex; sol_close

/-- `⟨ count -= count; count += 1; ⟩ count >= 1`: a state with
`count >= 1` is reached. -/
theorem bump : ⊨ᶠ dl!{ ⟨ count -= count; count += 1; ⟩ count >= 1 } := by
  sol_symex; sol_close

/-- A diamond over revert-only statements from some state reaches a state
where its postcondition holds. -/
theorem exists_of_diamond {C : Contract} {Γ₁ : Ctx} {P : Prog C [] Γ₁} {φ : Fml C Γ₁}
    (hP : P.revOnly = true) (σ : State C []) (h : holds σ (.modal .diamond P .nil φ)) :
    ∃ τ, holds τ φ := by
  rw [holds_modal_iff] at h
  have hr := Prog.run_revertOnly P hP σ
  unfold Prog.runSt at h
  revert h hr
  cases Prog.run σ P with
  | ok o => exact fun h _ => ⟨o.st, h.1⟩
  | error e => exact fun h hr => nomatch (hr e rfl).symm.trans h.1

/-- …but not `dec`'s total specification: where `count >= 1`, `revert();`
does not return. -/
theorem not_total :
    ¬ TotalSpec (call_part% 1 decCall) (call_part% 2 decCall) cdlIn![]{ count >= 1 }
      cdlIn![old, oldNet]{ find(storage, count) = find(old, count) - 1 }
      cdlIn![old, oldNet]{ true } := by
  obtain ⟨τ, hτ⟩ := exists_of_diamond rfl _ (bump (State.init _))
  exact TotalSpec.not_of_reverts τ hτ ⟨.revert, rfl, .inl rfl⟩

end AlwaysReverts

end Solidity.Examples.TotalSpecs.Benchmarks
