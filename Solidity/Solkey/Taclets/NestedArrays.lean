import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/NestedArrays.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "NestedArrays"] }
solc_import "../../../tests/migration/solkey-taclets/ast/NestedArrays.ast.json" hash 0xb4aa94c07b7fe83d as Solkey.Taclets.NestedArrays testing

/--
info: 19 functions (19 diamond, 0 box, 0 skip): 17 elaborated, 0 skipped, 0 excluded, 2 unsupported
unsupported fixedMatrixIntoDynamicMatrix: NestedArrays.sol:102: an array copy changes its element type
unsupported nestedFixedCopyClearsInnerAndOuterTails: NestedArrays.sol:166: an array copy changes its element type
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.NestedArrays.report)

/-- info: 17 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.NestedArrays decl
