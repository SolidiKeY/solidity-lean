import Solidity.Examples.Benchmark.TokenExtensions.RoleMint
import Solidity.Calculus.LeafExport.Tactic

/-!
# `RoleMint._mint` closed as a plain Lean goal

`Examples/Benchmark/TokenExtensions/RoleMint.lean` does not close `mintCore_obligation`:
the unchecked credit leaves `se5 +% se2` against both wrap cases (every other
clause is `mintCore_supplyFrame`).

`sol_export` (`Calculus/LeafExport/Tactic.lean`) reads its leaf as a goal over
`Int` and the storage reads as functions on `Int`; `sol_plain` closes it.
Back to the calculus through `sol_leaf_keep` (`Proves.closeValid`, that is
`Proves.closeHolds`).  The obligation is the benchmark's own, unchanged.
This module lives outside `Examples/Benchmark/` because that directory is the frozen
editor corpus (`vscode/test/perf/corpus-manifest.json`) and this proof is no input of it;
its declarations keep the names the census reads.
-/
namespace Solidity.Examples.Benchmark.LeafExport.RoleMint

open Solidity.Examples.Benchmark.TokenExtensions.RoleMint

local instance : InContract := ⟨RoleMint⟩
open scoped Scoped

/-- `_mint`'s walk, its leaves handed back. -/
def mintLeaves : (L : Prop) ×' (L → ⊢ mintCore_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  all_goals (sol_leaf_keep; exact l)

/-- `_mint`'s leaves, exported and closed by `sol_plain`. -/
theorem mint_leaf : mintLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_plain

/-- `RoleMint._mint`, every clause:
```solidity
ensures account != address(0) && _totalSupply == \old(_totalSupply) + amount;
ensures \old(_balances[account]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[account] == \old(_balances[account]) + amount;
ensures \old(_balances[account]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[account] == \old(_balances[account]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
ensures \forall address a; a != account -> _balances[a] == \old(_balances[a]);
function _mint(address account, uint amount) {
  require(account != address(0));
  _totalSupply += amount;
  unchecked { _balances[account] += amount; }
}
```
-/
theorem mint_proved : ⊢ mintCore_obligation := mintLeaves.2 mint_leaf

end Solidity.Examples.Benchmark.LeafExport.RoleMint
