import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/Expressions.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "Expressions"] }
solc_import "../../../tests/migration/solkey-taclets/ast/Expressions.ast.json" hash 0xd4833bdef31cc573 as Solkey.Taclets.Expressions testing

/--
info: 111 functions (101 diamond, 10 box, 0 skip): 111 elaborated, 0 skipped, 0 excluded, 0 unsupported
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.Expressions.report)

/-- info: 111 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Expressions decl
