import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/RequireAssert.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "RequireAssert"] }
solc_import "../../../tests/migration/solkey-taclets/ast/RequireAssert.ast.json" hash 0x64e86bac89cbe363 as Solkey.Taclets.RequireAssert testing

/--
info: 15 functions (10 diamond, 5 box, 0 skip): 15 elaborated, 0 skipped, 0 excluded, 0 unsupported
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.RequireAssert.report)

/-- info: 15 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.RequireAssert decl
