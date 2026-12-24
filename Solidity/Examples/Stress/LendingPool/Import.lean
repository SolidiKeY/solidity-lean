import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# The lending pool, adapted

`LendingPoolTry.sol` is `LendingPool.sol` with `@custom:key` specifications added and three statements
changed: each `if (!asset.transfer…(…)) revert TransferFailed();` is a `try`/`catch` that reverts
with the same error where the token returns `false` or reverts.  The two differ on a reverting token's revert
data: the original passes the token's own on.  `adapt` checks that nothing else changed.
-/
solc_import "LendingPoolTry.ast.json" hash 0x1b085a2299bdba2d
  as Solidity.Examples.Stress.LendingPool.Adapted.LendingPool testing

namespace Solidity.Examples.Stress.LendingPool.Adapted

#guard LendingPool.report.length == 19
#guard LendingPool.report.all fun r => match r.status with | .elaborated => true | _ => false

/-- One token call of the source, rewritten as a `try`. -/
def tryCall (source call : String) : String :=
  source.replace s!"if (!asset.{call}) revert TransferFailed();"
    (s!"try asset.{call} returns (bool ok) \{ if (!ok) revert TransferFailed(); }" ++
      " catch { revert TransferFailed(); }")

/-- The three rewrites that take the source to the adapted contract. -/
def adapt (source : String) : String :=
  ["transferFrom(msg.sender, address(this), amount)", "transfer(msg.sender, amount)",
    "transfer(to, amount)"].foldl tryCall source

/-- A source without its specification lines. -/
def bare (source : String) : List String :=
  (source.splitOn "\n").filter fun l => !l.trim.startsWith "/// @custom:key"

#guard bare (include_str "LendingPoolTry.sol") == (adapt (include_str "LendingPool.sol")).splitOn "\n"
#guard ((include_str "LendingPool.sol").splitOn "if (!asset.").length == 4

end Solidity.Examples.Stress.LendingPool.Adapted
