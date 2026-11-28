import Solidity.Frontend.Testing
import Solidity.Calculus.Symex
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.SolSpec

/-!
# A `fallback` or `receive` that breaks the contract invariant has no obligation

Claim: `FallbackInvariant.sol` declares `/// @custom:key invariant x == 0`,
`get()` with `assert(x == 0)` and `fallback() external { x = 1; }`. The testing
API (`node scripts/test-solidity.mjs FallbackInvariant.sol`) answers
`get: proved`, `fallback: internal` and exits 0: `get`'s obligation assumes the
invariant, and nothing checks that the fallback keeps it. With solc 0.8.34
(both pipelines) a call with any unknown selector runs the fallback, and the
next `get()` fails with `Panic(0x01)`. The same holds for `receive`.

Culprit: `tagOf` (Solidity/Frontend/SolcJson/Contract.lean:141): `receive` and
`fallback` are tagged `.internal`, "no name a transaction calls: no
obligation", although a transaction reaches both. Suggested fix: where the
contract or the function is specified, give `receive` and `fallback` the
invariant obligation of a public function (no parameters, `msg.value = 0` for a
`fallback` that is not `payable`), or refuse a contract invariant beside a
`receive`/`fallback` that writes state.

`get_spec` is the statement the testing API proves; the run shows the model
itself reaches the failing `assert`. No headline or endpoint theorem is involved.
-/

solc_import "FallbackInvariant.ast.json" hash 0x2b5ef04f616730d8
  as Imported.FallbackInvariant testing

namespace Solidity.Examples.RedTeam.Frontend.FallbackInvariant
open Solidity.Frontend
open scoped Solidity.Scoped

/-- The fallback is imported, and tagged as a function with no obligation. -/
example : (Imported.FallbackInvariant.report.map fun r => (r.sourceName, r.tag, r.status)) =
    [("get", .specified, .elaborated), ("fallback", .internal, .elaborated)] := by decide

/-- The obligation the testing API states for `get` (`testFormula`), with the invariant assumed. -/
theorem get_spec : Fml.Valid (cspec[Imported.FallbackInvariant]{ get }) := by
  sol_spec_try
/-- info: 'Solidity.Examples.RedTeam.Frontend.FallbackInvariant.get_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms get_spec

/-- How `get()` halts after the fallback, from the deployed (zero) storage. -/
noncomputable def haltAfterFallback : Option THalt :=
  match Prog.run (State.init Imported.FallbackInvariant) Imported.FallbackInvariant.fallback with
  | .ok o => (Prog.run o.st Imported.FallbackInvariant.get).halt?
  | .error h => some h

/-- In the model too, the fallback then `get()` fails the `assert`. -/
theorem get_panics_after_fallback : haltAfterFallback = some .panic := by
  decide +kernel

end Solidity.Examples.RedTeam.Frontend.FallbackInvariant
