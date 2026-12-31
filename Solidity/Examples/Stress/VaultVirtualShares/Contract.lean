import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.DecideComplete

/-!
# The stress-test vault, read from its Solidity source

`VaultVirtualShares.sol` is an ERC-4626 vault with virtual shares (offset 3) and
one virtual asset, written for this test from EIP-20 and EIP-4626. It is read
through the solc AST import, not `contract!{ … }`, because the import takes the
source verbatim: modifiers, events, custom errors, constants, an immutable and
unchecked blocks included (an event is read, but no log is modelled).

* `VaultVirtualShares`: the source as written. 18 of its 32 functions elaborate; the other 14
  are refused, all for one reason (`refusals` below).
* `VaultVirtualSharesTry`: `VaultVirtualSharesTry.sol`, the same source with the three token
  calls written `try … returns (…) { … } catch { revert TokenCallFailed(); }`
  (bodies of `totalAssets`, `_pull`, `_push`). All 32 functions elaborate; every
  specification and proof of this stress test is about it.
-/

solc_import "VaultVirtualShares.ast.json" hash 0x26396f2de1571a5f
  as Solidity.Examples.Stress.VaultVirtualShares.VaultVirtualShares testing
solc_import "VaultVirtualSharesTry.ast.json" hash 0x39d3bc4455fdb4a9
  as Solidity.Examples.Stress.VaultVirtualShares.VaultVirtualSharesTry testing

namespace Solidity.Examples.Stress.VaultVirtualShares

/-- The functions an import refuses, with the frontend's message. -/
def refusals (r : List Frontend.ImportRow) : List (String × String) :=
  (r.filter fun x => x.status.toStr != "elaborated").map fun x => (x.name, (x.reason.splitOn ": ")[1]!)

/-! `asset.balanceOf(address(this))` used as a value stops `totalAssets` and
the eleven functions that inline it; `!asset.transferFrom(…)`/`!asset.transfer(…)` stop
`_pull` and `_push`. -/
#guard VaultVirtualShares.report.length == 32
#guard refusals VaultVirtualShares.report ==
  (["totalAssets", "convertToShares", "convertToAssets", "maxWithdraw", "previewDeposit",
    "previewMint", "previewWithdraw", "previewRedeem", "deposit", "mint", "withdraw", "redeem"].map
      (·, "member access .balanceOf on a non-struct")) ++
  [("_pull", "asset.transferFrom(…)"), ("_push", "asset.transfer(…)")]
#guard VaultVirtualSharesTry.report.length == 32 && refusals VaultVirtualSharesTry.report == []

end Solidity.Examples.Stress.VaultVirtualShares
