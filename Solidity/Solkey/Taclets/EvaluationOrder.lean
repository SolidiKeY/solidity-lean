import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/EvaluationOrder.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "EvaluationOrder"] }
solc_import "../../../tests/migration/solkey-taclets/ast/EvaluationOrder.ast.json" hash 0x2011764c357afe49 as Solkey.Taclets.EvaluationOrder testing

/--
info: 57 functions (33 diamond, 23 box, 0 skip, 1 internal): 57 elaborated, 0 skipped, 0 excluded, 0 unsupported
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.EvaluationOrder.report)

/-- info: 56 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.EvaluationOrder decl
