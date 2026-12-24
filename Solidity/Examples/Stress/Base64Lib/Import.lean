import Solidity.Frontend.Testing
import Solidity.Calculus.SurfaceSpec

/-!
# `Base64Lib`: the source, through the solc JSON import

`Base64Lib.sol` is a Base64 (RFC 4648, section 4) codec over `bytes memory`
with an owned registry of encoded texts, written for this test. It is read by
`solc_import`, not `contract!{ … }`: the file is then the one solc 0.8.34
compiles (events, custom errors, modifiers, `constant`s, `unchecked`), and what
the frontend admits is measured on that source. The AST fixture is written by
`scripts/solc-ast.mjs`.

All ten rows (the constructor and nine functions) elaborate. The
compiler-made getters of the five `public` variables have no row.
-/

solc_import "Base64Lib.ast.json" hash 0x282220763e4c7308
  as Solidity.Examples.Stress.Base64Lib.Base64Lib testing

namespace Solidity.Examples.Stress.Base64Lib

#guard Base64Lib.report.length == 10
#guard Base64Lib.report.all (·.status == .elaborated)
#guard ["owner", "maxInput", "paused", "count", "authorOf"].all fun x =>
  Base64Lib.report.all (·.name != x)

end Solidity.Examples.Stress.Base64Lib
