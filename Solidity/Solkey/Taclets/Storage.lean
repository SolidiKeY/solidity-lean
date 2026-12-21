import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/Storage.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "Storage"] }
solc_import "../../../tests/migration/solkey-taclets/ast/Storage.ast.json" hash 0x722b1f36bedc5403 as Solkey.Taclets.Storage testing

/--
info: 122 functions (112 diamond, 7 box, 0 skip, 2 specified, 1 internal): 121 elaborated, 0 skipped, 0 excluded, 1 unsupported
unsupported recursiveStructMapping: Storage.sol:822: struct `Tree` (line 13) is recursive through a mapping: its default value is infinite, and the model's are finite
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.Storage.report)

/-- info: 118 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Storage decl
