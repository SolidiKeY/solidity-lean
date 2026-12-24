import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
/-!
# CdpVault: the contract and what the import refuses

`CdpVault.sol` is an original vault: ETH is locked, a stable token is minted against it at the
price of an oracle, and a position below the ratio can be liquidated. It is read through
`solc_import`, not `sol{}`, so that solc has compiled the source the statements are about.

Ten of its fifteen functions (the constructor counted) elaborate. The other five need the price,
the first result of `oracle.latestPrice()`: `_fetchPrice` assigns and `isLiquidatable` declares
a tuple from that call, `withdraw`, `mint` and `liquidate` call `_fetchPrice`.

`CdpVaultTry.sol` differs in its name, its `@custom:key` clauses and these two calls, written
`try oracle.latestPrice() returns (…) { … } catch { revert OracleCallFailed(); }` with that new
error. All of it elaborates. An oracle call that fails then reverts with other data.
`lastPrice`, in both, stores the price a call used; the clauses name it, as they cannot name
the oracle's answer.
-/
namespace Solidity.Examples.Stress.CdpVault
solc_import "CdpVault.ast.json" hash 0x186ae97aa26f253e
  as Solidity.Examples.Stress.CdpVault.CdpVault testing
solc_import "CdpVaultTry.ast.json" hash 0x1af88af8b5c48855
  as Solidity.Examples.Stress.CdpVault.CdpVaultTry testing
/-- The refusal of the oracle's two results. -/
def refusal : String := "a tuple assigned from neither a tuple, nor a call of a function of this contract, \
  nor `(bool ok, ) = a.call{value: v}(\"\")`"
/-! The refused functions of the unchanged source, with the refusal. -/
#guard (CdpVault.report.filter (·.status.toStr != "elaborated")).map (fun r => (r.name, r.reason)) = [
  ("withdraw", "CdpVault.sol:123: it calls `_fetchPrice`, which is left out: " ++ refusal),
  ("mint", "CdpVault.sol:141: it calls `_fetchPrice`, which is left out: " ++ refusal),
  ("liquidate", "CdpVault.sol:173: it calls `_fetchPrice`, which is left out: " ++ refusal),
  ("isLiquidatable", "CdpVault.sol:195: " ++ refusal), ("_fetchPrice", "CdpVault.sol:209: " ++ refusal)]
#guard CdpVault.report.length = 15
#guard CdpVaultTry.report.length = 15 && CdpVaultTry.report.all (·.status.toStr == "elaborated")
end Solidity.Examples.Stress.CdpVault
