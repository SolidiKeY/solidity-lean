import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/Payments.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "Payments"] }
solc_import "../../../tests/migration/solkey-taclets/ast/Payments.ast.json" hash 0x9030faecf4afbd95 as Solkey.Taclets.Payments testing

/--
info: 20 functions (2 diamond, 15 box, 3 skip): 16 elaborated, 3 skipped, 0 excluded, 1 unsupported
unsupported sendDiscardedResult: Payments.sol:68: the printed text does not parse: <input>:1:53: expected '='
skipped tryCalleePing: Payments.sol:103: tagged `@custom:key skip`
skipped tryCalleeGet: Payments.sol:118: tagged `@custom:key skip`
skipped externalCalleeCount: Payments.sol:149: tagged `@custom:key skip`
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.Payments.report)

/-- info: 16 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Payments decl
