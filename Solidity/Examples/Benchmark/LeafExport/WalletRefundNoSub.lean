import Solidity.Examples.Benchmark.Swc.WalletRefundNoSub
import Solidity.Calculus.LeafExport.Tactic

/-!
# `Wallet.deposit` closed as a plain Lean goal

`Examples/Benchmark/Swc/WalletRefundNoSub.lean` leaves `deposit_obligation` unknown
(`deposit`: unknown, the stuck payable-snapshot leaf of the identical `WalletOk.deposit_obligation` (`Swc/WalletOk.lean`).)

`sol_export` (`Calculus/LeafExport/Tactic.lean`) reads its leaf as a goal over
`Int` and the storage reads as functions on `Int`; `sol_plain` closes it.
Back to the calculus through `sol_leaf_keep` (`Proves.closeValid`, that is
`Proves.closeHolds`).  The obligation is the benchmark's own, unchanged.
-/
namespace Solidity.Examples.Benchmark.LeafExport.WalletRefundNoSub

open Solidity.Examples.Benchmark.Swc.WalletRefundNoSub

local instance : InContract := ⟨Wallet⟩
open scoped Scoped

/-- `deposit`'s walk, its leaves handed back. -/
def depositLeaves : (L : Prop) ×' (L → ⊢ deposit_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  all_goals (sol_leaf_keep; exact l)

/-- `deposit`'s leaves, exported and closed by `sol_plain`. -/
theorem deposit_leaf : depositLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_plain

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

end Solidity.Examples.Benchmark.LeafExport.WalletRefundNoSub
