import Solidity.Examples.Stress.AmmRouter.Swap

/-!
# Stress test: a two-pair router

`AmmRouter/AmmRouter.sol` is written for this test: an exact-input swap through two pairs, with a
deadline, a minimum output, a two-step owner, a pause, a lock, events, custom errors and an
`unchecked` counter. It enters as a solc AST (`solc_import`), not by `sol{ … }`: the file stays what
solc compiles, and each function gets its own verdict. **4 of its 12 functions elaborate**;
`Refused.sol` has one function for each construct refused in the others.

`AmmRouterTry.sol` elaborates. It changes 14 of the 190 lines: the contract's name; `getReserves`
returns `uint256`s and `swap` has no `bytes` argument (3 lines); six calls in expressions are
`try … catch { revert(); }` statements (7 lines); the swap no longer compares the receiver's
`balanceOf` before and after (3 lines). So **the minimum is proved of the output that the router asks
of the last pair and returns**, not of a balance. That the router keeps no tokens is not proved: a
specification cannot name a balance in another contract, and a state does not record the calls made.
`Variant.lean` has six specifications by `sol_prove`, `Swap.lean` the swap's from its runs.
-/

solc_import "AmmRouter/AmmRouter.ast.json" hash 0x243359a3067487c3
  as Solidity.Examples.Stress.AmmRouter.AmmRouter testing
solc_import "AmmRouter/Refused.ast.json" hash 0x140035ac4c5fbff2
  as Solidity.Examples.Stress.AmmRouter.Refused testing

namespace Solidity.Examples.Stress.AmmRouter

/-- The functions the importer refused, with its reasons. -/
def refusals (rs : List Frontend.ImportRow) : List (String × String) :=
  (rs.filter (·.status == .unsupported)).map fun r => (r.name, r.reason)

#guard AmmRouter.report.length == 12 && (refusals AmmRouter.report).map (·.1) ==
  ["constructor", "quoteExactInput", "swapExactTokensForTokens", "sweep", "_reserves", "_swap",
    "_safeTransfer", "_safeTransferFrom"]
/-- **One function per refused construct**: an external call as the right side of an assignment, as an
initializer, in a condition and as a tuple; a `bytes` argument; a return value narrower than a word;
and a specification that names a balance in another contract. -/
example : refusals Refused.report = [
    ("callInAssignment", "Refused.sol:19: pair.token0(…): the callee is not a function value"),
    ("callInDeclaration", "Refused.sol:23: member access .balanceOf on a non-struct"),
    ("callInCondition", "Refused.sol:29: token.transfer(…): the callee is not a function value"),
    ("tupleFromCall", "Refused.sol:33: a tuple assigned from neither a tuple, nor a call of a " ++
      "function of this contract, nor `(bool ok, ) = a.call{value: v}(\"\")`"),
    ("bytesArgument", "Refused.sol:38: mv1: an external call's argument is a value"),
    ("narrowReturn",
      "Refused.sol:41: a narrow return value of an external call needs a resolved self frame"),
    ("specOnForeignBalance",
      "Refused.sol:48: solidity.specificationSyntax: <input>:1:23: expected ';'")] := by decide

/-- info: 'Solidity.Examples.Stress.AmmRouter.swap_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms swap_after
/-- info: 'Solidity.Examples.Stress.AmmRouter.swap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms swap_spec
run_cmd for n in [``constructor_spec, ``getAmountOut_spec, ``setPaused_spec, ``transferOwnership_spec,
    ``acceptOwnership_spec, ``sweep_spec] do
  for a in ← Lean.collectAxioms n do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses {a}"

end Solidity.Examples.Stress.AmmRouter
