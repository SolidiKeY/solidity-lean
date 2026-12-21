import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/Modifiers.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "Modifiers"] }
solc_import "../../../tests/migration/solkey-taclets/ast/Modifiers.ast.json" hash 0x95ebe85550f215ff as Solkey.Taclets.Modifiers testing

/--
info: 27 functions (14 diamond, 0 box, 0 skip, 13 internal): 27 elaborated, 0 skipped, 0 excluded, 0 unsupported
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.Modifiers.report)

/-- info: 14 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Modifiers decl
