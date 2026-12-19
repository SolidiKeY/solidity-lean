import Solidity.Examples.Benchmark.Coin
import Solidity.Examples.TotalSpecs.Support

/-!
# `Coin.mint`, totally specified

`mint(receiver, amount)` (`Examples/Benchmark/Coin.lean`:
`require(msg.sender == minter); balances[receiver] += amount;`) reverts
where the caller is not the minter (`require`) or the balance overflows.
Its total specification: where the caller is the minter and the sum fits a
`uint`, it returns, the receiver's balance raised by `amount`, the minter and
every other balance where they were; otherwise it reverts.
-/

namespace Solidity.Examples.TotalSpecs.Coin

open Solidity.Examples.Benchmark.Coin

local instance : InContract := ⟨Coin⟩

open scoped Scoped

/-- `mint(r, amount);`, the call whose callee is specified. -/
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
  refine TotalSpec.ofValid' (args := call_part% 0 mintCall) ?_ ?_
  · sol_symex
    sol_close
  · sol_symex
    sol_close

end Solidity.Examples.TotalSpecs.Coin
