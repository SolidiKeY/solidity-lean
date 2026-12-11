import Solidity.Examples.Benchmark.SolkeyMisc.TimeLock
import Solidity.Tools.Counterexample

/-!
# Refutation: solkey `TimeLock.withdraw`

The `¬ ⊢ spec` theorem(s) of `Examples/Benchmark/SolkeyMisc/TimeLock.lean`, in that module's
namespace under the names the census reads.  They live here because the benchmark module is an
input of the editor corpus, frozen byte for byte (`vscode/test/perf/corpus-manifest.json`).
The counterexample store is that module's private one, restated.
-/
namespace Solidity.Examples.Benchmark.SolkeyMisc.TimeLock

attribute [local instance] instInContract
open scoped Scoped

/-- A store: `2` holds `5`, unlocked since time `1`. -/
private def store : Storage TimeLock :=
  .cons (.map (.cons (uintOfNat 2) (.prim (uintOfNat 5)) .nil) (.prim (uintOfNat 0)))
    (.cons (.map .nil (.prim (uintOfNat 0))) (.cons (.prim (uintOfNat 1)) .nil))

/-- `withdraw()`, `require(balances[msg.sender] > 0); require(timeNow > lockTime[msg.sender]);`
`balances[msg.sender] = 0; msg.sender.transfer(amount);`, against
`ensures net(msg.sender) == \old(net(msg.sender)) - \old(balances[msg.sender])`: refuted.
The contract `2`, holding `5` and credited `5` for itself, unlocked since time `1`,
withdraws from itself: the self-payment books nothing, so its net entry stays `0`, not `-5`. -/
theorem withdraw_refuted : ¬ (⊢ spec!{ withdraw }) := by
  refine Proves.not_of_not_valid (Fml.not_valid_of_peel []
    { State.ofStorage store with
      selfBalance := uintOfNat 5, tx := { msgSender := uintOfNat 2, selfAddress := uintOfNat 2 } }
    (Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ (by decide +kernel)))
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

end Solidity.Examples.Benchmark.SolkeyMisc.TimeLock
