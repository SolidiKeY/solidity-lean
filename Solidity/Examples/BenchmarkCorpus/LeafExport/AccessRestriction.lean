import Solidity.Examples.Benchmark.SolkeyBench.AccessRestriction
import Solidity.Calculus.LeafExport.Tactic

/-!
# `AccessRestriction.disown` closed as a plain Lean goal

`Examples/Benchmark/SolkeyBench/AccessRestriction.lean` does not close `disown_obligation`:
owner == address(0) after delAt(storage, owner) (delete) needs a
read-after-delete closer.

`sol_export` (`Calculus/LeafExport/Tactic.lean`) reads its leaf as a goal over
`Int` and the storage reads as functions on `Int`; `sol_plain` closes it.
Back to the calculus through `sol_leaf_keep` (`Proves.closeValid`, that is
`Proves.closeHolds`).  The obligation is the benchmark's own, unchanged.
This module lives outside `Examples/Benchmark/` because that directory is the frozen
editor corpus (`vscode/test/perf/corpus-manifest.json`) and this proof is no input of it;
its declarations keep the names the census reads.
-/
namespace Solidity.Examples.Benchmark.LeafExport.AccessRestriction

open Solidity.Examples.Benchmark.SolkeyBench.AccessRestriction

local instance : InContract := ⟨AccessRestriction⟩
open scoped Scoped

/-- `disown`'s walk, its leaves handed back. -/
def disownLeaves : (L : Prop) ×' (L → ⊢ disown_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  all_goals (sol_leaf_keep; exact l)

/-- `disown`'s leaves, exported and closed by `sol_plain`. -/
theorem disown_leaf : disownLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_plain

/-- `AccessRestriction.disown`, every clause:
```solidity
ensures \old(owner) == msg.sender && timeNow >= creationTime + 3628800 && owner == address(0);
function disown() public {
  if (msg.sender != owner) { revert(); }
  if (timeNow < creationTime + 6 weeks) { revert(); }
  delete owner;
}
```
-/
theorem disown_proved : ⊢ disown_obligation := disownLeaves.2 disown_leaf

end Solidity.Examples.Benchmark.LeafExport.AccessRestriction
