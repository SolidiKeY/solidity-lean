import Solidity.Solkey.Taclets.Calls
import Solidity.Tools.Counterexample

/-! `taclets/Calls.sol`'s functions false in the model, each refuted by a certified
counterexample (`sol_refute`).

`bitXorAverage(x, y)` asserts `(x & y) + (x ^ y) / 2 == (x + y) / 2` under the
diamond: `x + y` is checked `uint256` arithmetic, so at `x + y ≥ 2^256` (e.g.
`x = y = 2^255`) the call reverts and the diamond fails.  solkey proves it; the
identity itself holds wherever `x + y` does not overflow. -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.Calls.bitXorAverage.refuted :
    ¬ (⊢ Solkey.Taclets.Calls.bitXorAverage.problem) := by
  sol_refute
