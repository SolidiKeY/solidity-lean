import Solidity.Frontend.Testing

/-!
# The StringsLib contract

`StringsLib.sol`: conversions between numbers and text, string equality and a small label store,
written for this stress test in the style of a production library (custom errors, events, a modifier,
an owner, `unchecked` blocks, a library used through `using … for`).  It is written
independently and copies no published source; its functions are the usual ones of such a library.

It comes in through solc's JSON AST (`StringsLib.ast.json`, solc 0.8.34, `scripts/solc-ast.mjs`)
and not through `sol{…}`: the source stays the file solc accepts, unedited, and a function the
import refuses is a row of `StringsLib.report` instead of an error for the whole contract.
-/

solc_import "StringsLib.ast.json" hash 0x12c279d84d3a0517
  as Solidity.StringsLib.StringsLib testing
