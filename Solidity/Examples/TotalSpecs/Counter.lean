import Solidity.Examples.Benchmark.Counter
import Solidity.Examples.TotalSpecs.Support

/-!
# `Counter.dec`, totally specified

The benchmark's `dec()` (`Examples/Benchmark/Counter.lean`, `count -= 1;`)
reverts at `count == 0` by checked arithmetic.  Its box clause
(`requires count >= 1; ensures count == \old(count) - 1`) becomes a total
specification: `dec()` returns with the clause where `count >= 1` and
reverts where `count == 0`.  A caller then proves that a call returns
(`decReturns`, the diamond rule), and at the box owes no `requires`
(`decBox`).
-/

namespace Solidity.Examples.TotalSpecs.Counter

open Solidity.Examples.Benchmark.Counter

local instance : InContract := ⟨Counter⟩

open scoped Scoped

/-- `dec();`, the call whose callee is specified. -/
def decCall : Fml Counter [] := dl!{ [ dec(); ] true }

/-- `requires count >= 1; ensures count == \old(count) - 1;` as normal
behavior, a revert otherwise, of `function dec() { count -= 1; }`, for a
call in any context `Γ`. -/
theorem dec_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 decCall)
      cdlIn![]{ count >= 1 }
      cdlIn![old, oldNet]{ find(storage, count) = find(old, count) - 1 }
      cdlIn![old, oldNet]{ true } := by
  refine TotalSpec.ofValid' (args := Args.nil (Γ := Γ)) ?_ ?_
  · sol_symex
    sol_close
  · sol_symex
    sol_close

/-- `count == 3 → ⟨ dec(); ⟩ count == 2`: the call returns, by
`dec_total` at the diamond. -/
theorem decReturns : ⊨ᶠ dl!{ count == 3 → ⟨ dec(); ⟩ count == 2 } := by
  total_contract .nonpayable dec_total
  case pre =>
    sol_symex
    sol_close
  case post =>
    sol_symex
    sol_close

/-- `c == count → [ dec(); ] count == c - 1`, by `dec_total` at the box:
no `requires` owed, since `dec()` reverts where it fails. -/
theorem decBox : ⊨ᶠ dl!{ c == count → [ dec(); ] count == c - 1 } := by
  total_contract_box .nonpayable dec_total
  case pre =>
    sol_symex
    sol_close
  case post =>
    sol_symex
    sol_close

end Solidity.Examples.TotalSpecs.Counter
