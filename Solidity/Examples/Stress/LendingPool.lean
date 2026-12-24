import Solidity.Frontend.Testing
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# Stress test: a lending pool, as written

`LendingPool/LendingPool.sol` is a single-asset pool written for this test: deposits earn shares,
loans grow by a borrow index accrued per second, positions have a collateral factor, and unhealthy
ones can be liquidated.  It uses events, custom errors, modifiers, access control and `unchecked`.
It comes in through the solc AST importer: `sol{ }` would mean retyping it, and
the point is to measure the source file as solc reads it.

This module pins what the importer admits of that file, unchanged.  Six of the fifteen external and
public functions and two of the three private helpers are refused, all for one construct: the `bool` of an
external call used as an expression, `if (!asset.transfer(...)) revert ...`.

* `Import.lean`: the pool with those three statements rewritten as `try`/`catch`, all admitted.
* `Functions.lean`: the functions whose annotated specification is proved.
* `Operations.lean`: what is proved of the others.
* `Properties.lean`: the two contract-wide properties, and why the second is about an accrued pool.
* `Gaps.lean`: each automation failure as a small checked fact.
-/
solc_import "LendingPool/LendingPool.ast.json" hash 0xdb7d13e10c65184e
  as Solidity.Examples.Stress.LendingPool.LendingPool testing

namespace Solidity.Examples.Stress.LendingPool

/-- The refused rows of an import, each with the importer's reason. -/
def refused (rows : List Frontend.ImportRow) : List (String × String) :=
  rows.filterMap fun r => match r.status with
    | .elaborated => none
    | _ => some (r.name, r.reason)

#guard LendingPool.report.length == 19
#guard refused LendingPool.report == [
  ("deposit", "LendingPool.sol:123: asset.transferFrom(…): the callee is not a function value"),
  ("withdraw", "LendingPool.sol:136: asset.transfer(…): the callee is not a function value"),
  ("borrow", "LendingPool.sol:151: asset.transfer(…): the callee is not a function value"),
  ("repay", "LendingPool.sol:165: asset.transferFrom(…): the callee is not a function value"),
  ("liquidate", "LendingPool.sol:172: asset.transferFrom(…): the callee is not a function value"),
  ("collectReserves", "LendingPool.sol:206: asset.transfer(…): the callee is not a function value"),
  ("_pull", "LendingPool.sol:230: asset.transferFrom(…): the callee is not a function value"),
  ("_push", "LendingPool.sol:234: asset.transfer(…): the callee is not a function value")]

end Solidity.Examples.Stress.LendingPool
