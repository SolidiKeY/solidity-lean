import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/Memory.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "Memory"] }
solc_import "../../../tests/migration/solkey-taclets/ast/Memory.ast.json" hash 0xac966eb60883d4f8 as Solkey.Taclets.Memory testing

/--
info: 128 functions (120 diamond, 6 box, 0 skip, 2 internal): 125 elaborated, 0 skipped, 0 excluded, 3 unsupported
unsupported storageMatrixCopyToMemory: Memory.sol:652: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported memoryStructPushAfterPopReadsZero: Memory.sol:679: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported memoryStructCopyIntoStructArrayElementClearsOld: Memory.sol:692: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.Memory.report)

/-- info: 123 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Memory decl
