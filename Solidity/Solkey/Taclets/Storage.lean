import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-!
# solkey's `taclets/Storage.sol`, imported from solc's AST

The fixture is `tests/migration/solkey-taclets/ast/Storage.ast.json`, written by
`scripts/solc-ast.mjs` from the taclets snapshot
(`tests/migration/solkey-taclets/solkey`, solkey `664dd69818`); the script
rewrites the hash below.  The contract is named after its file.  The import is
`testing`, which keeps the `@custom:key` clauses of a specified function, so
`spec[N]{f}` states its obligation (`Solidity/Goals/SolkeyTaclets.lean`).
-/

solc_import "../../../tests/migration/solkey-taclets/ast/Storage.ast.json" hash 0x722b1f36bedc5403 as Solkey.Taclets.Storage testing

/-! What the import made of each function: an unsupported one has no program
and no obligation, with the reason. -/

/--
info: 122 functions (112 diamond, 7 box, 0 skip, 2 specified, 1 internal): 121 elaborated, 0 skipped, 0 excluded, 1 unsupported
unsupported recursiveStructMapping: Storage.sol:822: struct `Tree` (line 13) is recursive through a mapping: its default value is infinite, and the model's are finite
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.Storage.report)

/-! Each obligation as solkey states it, `Solkey.Taclets.Storage.f.problem`, an
entry of `Solkey.Taclets.Storage.problems` (`Frontend/Problems.lean`); not compiled:
the scoped `sol_prove` reads an obligation by its value. -/

/-- info: 118 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Storage decl
