import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-!
# solkey's `taclets/NestedArrays.sol`, imported from solc's AST

The fixture is `tests/migration/solkey-taclets/ast/NestedArrays.ast.json`, written by
`scripts/solc-ast.mjs` from the taclets snapshot
(`tests/migration/solkey-taclets/solkey`, solkey `664dd69818`); the script
rewrites the hash below.  The contract is named after its file.  The import is
`testing`, which keeps the `@custom:key` clauses of a specified function, so
`spec[N]{f}` states its obligation (`Solidity/Goals/SolkeyTaclets.lean`).
-/

solc_import "../../../tests/migration/solkey-taclets/ast/NestedArrays.ast.json" hash 0xb4aa94c07b7fe83d as Solkey.Taclets.NestedArrays testing

/-! What the import made of each function: an unsupported one has no program
and no obligation, with the reason. -/

/--
info: 19 functions (19 diamond, 0 box, 0 skip): 17 elaborated, 0 skipped, 0 excluded, 2 unsupported
unsupported fixedMatrixIntoDynamicMatrix: NestedArrays.sol:102: an array copy changes its element type
unsupported nestedFixedCopyClearsInnerAndOuterTails: NestedArrays.sol:166: an array copy changes its element type
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.NestedArrays.report)

/-! Each obligation as solkey states it, `Solkey.Taclets.NestedArrays.f.problem`, an
entry of `Solkey.Taclets.NestedArrays.problems` (`Frontend/Problems.lean`); not compiled:
the scoped `sol_prove` reads an obligation by its value. -/

/-- info: 17 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.NestedArrays decl
