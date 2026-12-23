import Solidity.Examples.Benchmark.Tokens.ERC20
import Solidity.Calculus.LeafExport.Tactic

/-!
# ERC20 leaves closed as plain Lean goals

`Examples/Benchmark/Tokens/ERC20.lean` does not close `approve`: after
`sol_prove` its one leaf is the guarded two-key allowance frame, which the
closer's fragment excludes.  `sol_export` (`Calculus/LeafExport/Tactic.lean`)
turns the leaf into a goal over `Int` and functions `Int → Int → Int`
(`allowance` before and after the write, the frame as a disequality of
keys), and `grind` closes it.  The proof goes back to the calculus through
`sol_leaf_keep` (`Proves.closeValid`, that is `Proves.closeHolds`).
This module lives outside `Examples/Benchmark/` because that directory is the frozen
editor corpus (`vscode/test/perf/corpus-manifest.json`) and this proof is no input of it;
its declarations keep the names the census reads.
-/
namespace Solidity.Examples.Benchmark.LeafExport.ERC20

open Solidity.Examples.Benchmark.Tokens.ERC20

local instance : InContract := ⟨ERC20⟩
open scoped Scoped

/-- The full `approve` obligation, every clause and frame:
```solidity
ensures \result && allowance[msg.sender][spender] == amount;
ensures totalSupply == \old(totalSupply);
ensures \forall address a; balanceOf[a] == \old(balanceOf[a]);
assignable allowance[msg.sender][spender];
function approve(address spender, uint amount) returns (bool) {
  allowance[msg.sender][spender] = amount;
  return true;
}
``` -/
theorem approve_proved : ⊢ spec_approve := by
  sol_prove
  all_goals sol_export
  all_goals grind

end Solidity.Examples.Benchmark.LeafExport.ERC20
