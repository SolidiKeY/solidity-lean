import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-!
# solkey's `taclets/EvaluationOrder.sol`, imported from solc's AST

The fixture is `tests/migration/solkey-taclets/ast/EvaluationOrder.ast.json`, written by
`scripts/solc-ast.mjs` from the taclets snapshot
(`tests/migration/solkey-taclets/solkey`, solkey `664dd69818`); the script
rewrites the hash below.  The contract is named after its file.  The import is
`testing`, which keeps the `@custom:key` clauses of a specified function, so
`spec[N]{f}` states its obligation (`Solidity/Goals/SolkeyTaclets.lean`).
-/

solc_import "../../../tests/migration/solkey-taclets/ast/EvaluationOrder.ast.json" hash 0x2011764c357afe49 as Solkey.Taclets.EvaluationOrder testing

/-! What the import made of each function: an unsupported one has no program
and no obligation, with the reason. -/

/--
info: 57 functions (33 diamond, 23 box, 0 skip, 1 internal): 57 elaborated, 0 skipped, 0 excluded, 0 unsupported
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.EvaluationOrder.report)

/-! Each obligation as solkey states it, `Solkey.Taclets.EvaluationOrder.f.problem`, an
entry of `Solkey.Taclets.EvaluationOrder.problems` (`Frontend/Problems.lean`); not compiled:
the scoped `sol_prove` reads an obligation by its value. -/

/-- info: 56 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.EvaluationOrder decl
