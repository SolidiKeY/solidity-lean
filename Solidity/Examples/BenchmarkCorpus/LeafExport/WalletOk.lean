import Solidity.Examples.Benchmark.Swc.WalletOk
import Solidity.Calculus.LeafExport.Tactic

/-!
# `Wallet.deposit` closed as a plain Lean goal

`Examples/Benchmark/Swc/WalletOk.lean` leaves `deposit_obligation` unknown
(`deposit`: unknown. `sol_prove` leaves one leaf: after the payable snapshot `{ old := storage ‖ net := … ‖ selfBalance := … }` and the save of `balances[msg.sender]`, `find(storage, balances[msg.sender]) = find(old, balances[msg.sender]) + msg.value`. The closer does not resolve `old` through the parallel payable update (the gap of `Benchmark/Defi/Escrow.lean`'s `deposit`).)

`sol_export` (`Calculus/LeafExport/Tactic.lean`) reads its leaf as a goal over
`Int` and the storage reads as functions on `Int`; `omega` closes it.
Back to the calculus through `sol_leaf_keep` (`Proves.closeValid`, that is
`Proves.closeHolds`).  The obligation is the benchmark's own, unchanged.
This module lives outside `Examples/Benchmark/` because that directory is the frozen
editor corpus (`vscode/test/perf/corpus-manifest.json`) and this proof is no input of it;
its declarations keep the names the census reads.
-/
namespace Solidity.Examples.Benchmark.LeafExport.WalletOk

open Solidity.Examples.Benchmark.Swc.WalletOk

local instance : InContract := ⟨Wallet⟩
open scoped Scoped

/-- `deposit`'s walk, its leaves handed back. -/
def depositLeaves : (L : Prop) ×' (L → ⊢ deposit_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  all_goals (sol_leaf_keep; exact l)

/-- `deposit`'s leaves, exported and closed by `omega`. -/
theorem deposit_leaf : depositLeaves.1 := by
  show Fml.Valid _
  sol_export
  omega

/-- `Wallet.deposit`, every clause:
```solidity
ensures balances[msg.sender] == \old(balances[msg.sender]) + msg.value;
function deposit() public payable {
  require(balances[msg.sender] + msg.value > balances[msg.sender]);
  balances[msg.sender] += msg.value;
}
```
-/
theorem deposit_proved : ⊢ deposit_obligation := depositLeaves.2 deposit_leaf

end Solidity.Examples.Benchmark.LeafExport.WalletOk
