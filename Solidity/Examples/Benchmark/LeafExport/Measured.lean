import Solidity.Examples.Benchmark.Swc.WalletOk
import Solidity.Calculus.LeafExport.Measure

/-!
# The export measured on a benchmark unknown

`#sol_export_measure φ` (`Solidity.Calculus.LeafExport.Measure`) runs
`sol_prove` on `⊢ φ`, exports each leaf and tries `omega`, `grind`,
`bv_decide`, `sol_plain` and `sol_div_plain` on it, printing one line per
leaf; it adds no declaration.
-/
namespace Solidity.Examples.Benchmark.LeafExport.Measured

/- `Wallet.deposit` (`balances[msg.sender] += msg.value`): its one leaf is
exported and closed (`leaf 1: closed by omega | grind | sol_plain`);
`WalletOk.lean` here proves it. -/
/--
info: Swc.WalletOk.deposit_obligation: 1 leaves
  leaf 1: closed by omega | grind | sol_plain, 8 state premises dropped
-/
#guard_msgs in #sol_export_measure Swc.WalletOk.deposit_obligation

/- The open outcome, `exported, open`, is pinned for six leaves in
`SelfCaller.lean` here. -/

end Solidity.Examples.Benchmark.LeafExport.Measured
