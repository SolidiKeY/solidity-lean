import Solidity.Examples.Benchmark.Swc.HashForEther
import Solidity.Tools.Counterexample

/-!
# Refutation: SWC-100 `HashForEther._sendWinnings`

The `¬ ⊢ spec` theorem(s) of `Examples/Benchmark/Swc/HashForEther.lean`, in that module's
namespace under the names the census reads.  They live here because the benchmark module is an
input of the editor corpus, frozen byte for byte (`vscode/test/perf/corpus-manifest.json`).
-/
namespace Solidity.Examples.Benchmark.Swc.HashForEther

attribute [local instance] instInContract
open scoped Scoped

/-- `_sendWinnings()`, `payable(msg.sender).transfer(address(this).balance)`, against
`ensures msg.sender % 4294967296 == 0`: refuted.  A sender that is no winner
(`uint32(msg.sender) != 0`) calls it and the call returns, unguarded. -/
theorem _sendWinnings_refuted : ¬ (⊢ spec!{ _sendWinnings }) := by sol_refute

end Solidity.Examples.Benchmark.Swc.HashForEther
