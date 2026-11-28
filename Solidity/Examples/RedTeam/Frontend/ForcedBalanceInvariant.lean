import Solidity.Frontend.Testing
import Solidity.Calculus.Symex
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.SolSpec

/-!
# An invariant over `address(this).balance` is assumed although ether can be forced in

Claim: `ForcedBalanceInvariant.sol` declares
`/// @custom:key invariant address(this).balance == 0` and `get()` with
`assert(address(this).balance == 0)`; no function is `payable`. The testing API
answers `get: proved` and exits 0. With solc 0.8.34 (both pipelines, Osaka),
after `new Bomb{value: 1}(payable(c))` with
`contract Bomb { constructor(address payable to) payable { selfdestruct(to); } }`
the contract holds 1 wei and `c.get()` fails with `Panic(0x01)`: a foreign
`SELFDESTRUCT`, a block reward or a withdrawal credits an account without
running its code (`docs/solidity-scope.md`, G06 Q1, keeps such credits in scope).

Culprit: the specified obligation (`SpecPiecesContextV1.invariants`, Solidity/Calculus/SurfaceSpec.lean:648,
the invariants "assumed and owed", read at line 366 as `selfBalance`): an
invariant over the contract's own balance is assumed at entry as the previous
call left it. Suggested fix: assume a balance-reading invariant only after an
arbitrary credit (`selfBalance := selfBalance + c` for a fresh `c ≥ 0`), which
admits the monotone forms (`total <= address(this).balance`) and refuses this one.

`get_spec` is the statement the testing API proves. No headline or endpoint
theorem is involved.
-/

solc_import "ForcedBalanceInvariant.ast.json" hash 0x12b6bbd0a59a5e47
  as Imported.ForcedBalanceInvariant testing

namespace Solidity.Examples.RedTeam.Frontend.ForcedBalanceInvariant
open Solidity.Frontend
open scoped Solidity.Scoped

#guard Imported.ForcedBalanceInvariant.report.all fun r =>
  r.tag == .specified && r.status == .elaborated

/-- The obligation the testing API states for `get` (`testFormula`), with the invariant assumed. -/
theorem get_spec :
    Fml.Valid (cspec[Imported.ForcedBalanceInvariant]{ get }) := by
  sol_spec_try

/-- info: 'Solidity.Examples.RedTeam.Frontend.ForcedBalanceInvariant.get_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms get_spec

end Solidity.Examples.RedTeam.Frontend.ForcedBalanceInvariant
