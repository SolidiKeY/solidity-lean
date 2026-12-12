import Solidity.Examples.Benchmark.FixedPoint.FeeSplit
import Solidity.Calculus.LeafExport.Div

/-!
# `FeeSplit.pendingPayment` closed as a plain Lean goal

`Examples/Benchmark/FixedPoint/FeeSplit.lean` leaves `pendingPayment_obligation` unknown
(`_pendingPayment`: at most the pro-rata part. Unknown.)

`sol_export` (`Calculus/LeafExport/Tactic.lean`) reads its leaf as a goal over
`Int` and the storage reads as functions on `Int`; `sol_div_plain` closes it.
Back to the calculus through `sol_leaf_keep` (`Proves.closeValid`, that is
`Proves.closeHolds`).  The obligation is the benchmark's own, unchanged.
-/
namespace Solidity.Examples.Benchmark.LeafExport.FeeSplit

open Solidity.Examples.Benchmark.FixedPoint.FeeSplit

local instance : InContract := ⟨FeeSplit⟩
open scoped Scoped

/-- `pendingPayment`'s walk, its leaves handed back. -/
def pendingPaymentLeaves : (L : Prop) ×' (L → ⊢ pendingPayment_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  all_goals (sol_leaf_keep; exact l)

/-- `pendingPayment`'s leaves, exported and closed by `sol_div_plain`. -/
theorem pendingPayment_leaf : pendingPaymentLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_div_plain

/-- `FeeSplit.pendingPayment`, every clause:
```solidity
ensures (\result + alreadyReleased) * totalShares <= totalReceived * shares;
function pendingPayment(uint256 totalReceived, uint256 shares, uint256 totalShares, uint256 alreadyReleased)
    public pure returns (uint256) {
  return (totalReceived * shares) / totalShares - alreadyReleased;
}
```
-/
theorem pendingPayment_proved : ⊢ pendingPayment_obligation := pendingPaymentLeaves.2 pendingPayment_leaf

end Solidity.Examples.Benchmark.LeafExport.FeeSplit
