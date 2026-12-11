import Solidity.Examples.Benchmark.Swc.WalletRefundNoSub
import Solidity.Tools.Counterexample

/-!
# Refutation: SWC-105 `Wallet.refund` without debit

The `¬ ⊢ spec` theorem(s) of `Examples/Benchmark/Swc/WalletRefundNoSub.lean`, in that module's
namespace under the names the census reads.  They live here because the benchmark module is an
input of the editor corpus, frozen byte for byte (`vscode/test/perf/corpus-manifest.json`).
The counterexample store is that module's private one, restated.
-/
namespace Solidity.Examples.Benchmark.Swc.WalletRefundNoSub

attribute [local instance] instInContract
open scoped Scoped

/-- Account `1` credited `5`; the creator is `0`. -/
private def creditedStore : Storage Wallet :=
  .cons (.prim (uintOfNat 0))
    (.cons (.map (.cons (uintOfNat 1) (.prim (uintOfNat 5)) .nil)
      (.prim (uintOfNat 0))) .nil)

/-- `refund()`, `msg.sender.transfer(balances[msg.sender])` with no debit, against
`ensures balances[msg.sender] == 0`: refuted.  Account `1`, credited `5` in a wallet
holding `5`, is paid and keeps its credit `5`. -/
theorem refund_refuted : ¬ (⊢ spec!{ refund }) := by
  refine Proves.not_of_not_valid (Fml.not_valid_of_peel []
    { State.ofStorage creditedStore with
      selfBalance := uintOfNat 5, tx := { msgSender := uintOfNat 1, selfAddress := uintOfNat 2 } }
    (Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ (by decide +kernel)))
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

end Solidity.Examples.Benchmark.Swc.WalletRefundNoSub
