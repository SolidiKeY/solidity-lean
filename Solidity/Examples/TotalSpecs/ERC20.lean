import Solidity.Examples.Benchmark.ERC20
import Solidity.Examples.TotalSpecs.Support

/-!
# ERC20's `_burn`, totally specified

`_burn(holder, amount)` (`Examples/Benchmark/ERC20.lean`:
`balanceOf[holder] -= amount; totalSupply -= amount;`) reverts by checked
arithmetic where the holder's balance or the supply is short.  Its total
specification: where both cover `amount`, it returns, both lowered by
`amount`, every other balance and every allowance where it was; otherwise it
reverts.
-/

namespace Solidity.Examples.TotalSpecs.ERC20

open Solidity.Examples.Benchmark.ERC20

local instance : InContract := ⟨ERC20⟩

open scoped Scoped

/-- `_burn(h, amount);`, the call whose callee is specified. -/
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
  refine TotalSpec.ofValid' (args := call_part% 0 burnCall) ?_ ?_
  · sol_symex
    sol_close
  · sol_symex
    sol_close

end Solidity.Examples.TotalSpecs.ERC20
