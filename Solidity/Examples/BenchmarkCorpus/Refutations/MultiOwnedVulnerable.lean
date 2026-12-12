import Solidity.Examples.Benchmark.Swc.MultiOwnedVulnerable
import Solidity.Tools.Counterexample

/-!
# Refutation: SWC-105 `MultiOwnable.newOwner`

The `¬ ⊢ spec` theorem(s) of `Examples/Benchmark/Swc/MultiOwnedVulnerable.lean`, in that module's
namespace under the names the census reads.  They live here because the benchmark module is an
input of the editor corpus, frozen byte for byte (`vscode/test/perf/corpus-manifest.json`).
The counterexample store is that module's private one, restated.
-/
namespace Solidity.Examples.Benchmark.Swc.MultiOwnedVulnerable

attribute [local instance] instInContract
open scoped Scoped

/-- Root `1`, the only owner. -/
private def rootStore : Storage MultiOwnable :=
  .cons (.prim (uintOfNat 1))
    (.cons (.map (.cons (uintOfNat 1) (.prim (uintOfNat 1)) .nil)
      (.prim (uintOfNat 0))) .nil)

/-- `newOwner(address _owner)`, `require(_owner != 0); owners[_owner] = msg.sender; return true;`
with no `onlyOwner`, against `ensures \old(owners[msg.sender]) != 0 && owners[_owner] == msg.sender
&& \result`: refuted.  Account `7`, no owner under root `1`, calls `newOwner(7)` and returns. -/
theorem newOwner_refuted : ¬ (⊢ spec!{ newOwner }) := by
  refine Proves.not_of_not_valid (Fml.not_valid_of_peel [(.user "_owner", .uint (uintOfNat 7))]
    { State.ofStorage rootStore with tx := { msgSender := uintOfNat 7 } }
    (Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ (by decide +kernel)))
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

end Solidity.Examples.Benchmark.Swc.MultiOwnedVulnerable
