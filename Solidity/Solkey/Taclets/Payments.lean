import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-!
# solkey's `taclets/Payments.sol`, imported from solc's AST

The fixture is `tests/migration/solkey-taclets/ast/Payments.ast.json`, written by
`scripts/solc-ast.mjs` from the taclets snapshot
(`tests/migration/solkey-taclets/solkey`, solkey `664dd69818`); the script
rewrites the hash below.  The contract is named after its file.  The import is
`testing`, which keeps the `@custom:key` clauses of a specified function, so
`spec[N]{f}` states its obligation (`Solidity/Goals/SolkeyTaclets.lean`).
-/

solc_import "../../../tests/migration/solkey-taclets/ast/Payments.ast.json" hash 0x9030faecf4afbd95 as Solkey.Taclets.Payments testing

/-! What the import made of each function: an unsupported one has no program
and no obligation, with the reason. -/

/--
info: 20 functions (2 diamond, 15 box, 3 skip): 16 elaborated, 3 skipped, 0 excluded, 1 unsupported
unsupported sendDiscardedResult: Payments.sol:68: the printed text does not parse: <input>:1:53: expected '='
skipped tryCalleePing: Payments.sol:103: tagged `@custom:key skip`
skipped tryCalleeGet: Payments.sol:118: tagged `@custom:key skip`
skipped externalCalleeCount: Payments.sol:149: tagged `@custom:key skip`
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.Payments.report)

/-! Each obligation as solkey states it, `Solkey.Taclets.Payments.f.problem`, an
entry of `Solkey.Taclets.Payments.problems` (`Frontend/Problems.lean`); not compiled:
the scoped `sol_prove` reads an obligation by its value. -/

/-- info: 16 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Payments decl
