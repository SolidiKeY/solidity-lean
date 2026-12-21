import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-!
# solkey's `taclets/Memory.sol`, imported from solc's AST

The fixture is `tests/migration/solkey-taclets/ast/Memory.ast.json`, written by
`scripts/solc-ast.mjs` from the taclets snapshot
(`tests/migration/solkey-taclets/solkey`, solkey `664dd69818`); the script
rewrites the hash below.  The contract is named after its file.  The import is
`testing`, which keeps the `@custom:key` clauses of a specified function, so
`spec[N]{f}` states its obligation (`Solidity/Goals/SolkeyTaclets.lean`).
-/

solc_import "../../../tests/migration/solkey-taclets/ast/Memory.ast.json" hash 0xac966eb60883d4f8 as Solkey.Taclets.Memory testing

/-! What the import made of each function: an unsupported one has no program
and no obligation, with the reason. -/

/--
info: 128 functions (120 diamond, 6 box, 0 skip, 2 internal): 125 elaborated, 0 skipped, 0 excluded, 3 unsupported
unsupported storageMatrixCopyToMemory: Memory.sol:652: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported memoryStructPushAfterPopReadsZero: Memory.sol:679: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported memoryStructCopyIntoStructArrayElementClearsOld: Memory.sol:692: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.Memory.report)

/-! Each obligation as solkey states it, `Solkey.Taclets.Memory.f.problem`, an
entry of `Solkey.Taclets.Memory.problems` (`Frontend/Problems.lean`); not compiled:
the scoped `sol_prove` reads an obligation by its value. -/

/-- info: 123 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Memory decl
