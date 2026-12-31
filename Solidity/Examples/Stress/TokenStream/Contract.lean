import Solidity.Frontend.Testing
import Solidity.Calculus.SurfaceSpec

/-!
# Token stream: the contract through the solc importer

`TokenStream.sol` is written for this test. It enters through `solc_import`, not `sol{ }`: solc checks
the file, and the admission report gives each refusal a value.

* `Original`: as written. Three functions are refused, at the ERC-20 call negated in an `if`.
* `Tried`: `TokenStreamTry.sol`. Only the four transfers differ: each is
  `try … returns (bool ok) { if (!ok) revert TransferFailed(); } catch { revert TransferFailed(); }`,
  and in `cancel` the `amount > 0 &&` before the call is an enclosing `if`. A token that reverts
  makes `Original` revert with the token's data, `Tried` with `TransferFailed`.
-/

solc_import "TokenStream.ast.json" hash 0x55b4911eb1c06e79
  as Solidity.Examples.Stress.TokenStream.Original.TokenStream testing
solc_import "TokenStreamTry.ast.json" hash 0xeb3cf5dc4864c6fc
  as Solidity.Examples.Stress.TokenStream.Tried.TokenStream testing

namespace Solidity.Examples.Stress.TokenStream

/-- The functions an import refuses, each with the reason. -/
def refusals (r : List Frontend.ImportRow) : List (String × String) :=
  r.filterMap fun f => match f.status with
    | .elaborated => none
    | _ => some (f.name, f.reason)

#guard Original.TokenStream.report.length == 12 && Tried.TokenStream.report.length == 12
#guard refusals Original.TokenStream.report ==
  [("createStream", "TokenStream.sol:87: token.transferFrom(…): the callee is not a function value"),
   ("withdraw", "TokenStream.sol:147: token.transfer(…): the callee is not a function value"),
   ("cancel", "TokenStream.sol:160: token.transfer(…): the callee is not a function value")]
#guard refusals Tried.TokenStream.report == []

end Solidity.Examples.Stress.TokenStream
