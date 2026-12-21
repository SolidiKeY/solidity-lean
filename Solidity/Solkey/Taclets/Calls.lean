import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-!
# solkey's `taclets/Calls.sol`, imported from solc's AST

The fixture is `tests/migration/solkey-taclets/ast/Calls.ast.json`, written by
`scripts/solc-ast.mjs` from the taclets snapshot
(`tests/migration/solkey-taclets/solkey`, solkey `664dd69818`); the script
rewrites the hash below.  The contract is named after its file.  The import is
`testing`, which keeps the `@custom:key` clauses of a specified function, so
`spec[N]{f}` states its obligation (`Solidity/Goals/SolkeyTaclets.lean`).
-/

solc_import "../../../tests/migration/solkey-taclets/ast/Calls.ast.json" hash 0xaa474f2dd7fc0c82 as Solkey.Taclets.Calls testing

/-! What the import made of each function: an unsupported one has no program
and no obligation, with the reason. -/

/--
info: 122 functions (74 diamond, 6 box, 1 skip, 3 specified, 38 internal): 106 elaborated, 1 skipped, 0 excluded, 15 unsupported
unsupported tupleTargetIndexBeforeStores: Calls.sol:351: xs[i]: a tuple's target that reads i, another
unsupported tupleTargetKeyBeforeStores: Calls.sol:357: valuesMap[i]: a tuple's target that reads i, another
unsupported tupleCallTargetIndexBeforeStores: Calls.sol:364: xs[i]: a tuple's target that reads i, another
unsupported tupleTargetBaseBeforeStores: Calls.sol:372: xs[0]: a tuple's target that reads xs, another
unsupported tupleStoragePointerBaseBeforeStores: Calls.sol:380: p.value: a tuple's target that reads p, another
unsupported tupleStorageStructCopiedAtStore: Calls.sol:387: a tuple assignment to two targets that are not stack locals
unsupported tupleStorageArrayCopiedAtStore: Calls.sol:397: a tuple assignment to two targets that are not stack locals
unsupported tupleStorageCopyAfterValues: Calls.sol:411: tupleToken: a tuple's reference target must be a local alias
unsupported tupleDeclarationCopiesAtStore: Calls.sol:417: m: a reference type needs a data location
unsupported tupleStoragePointerFromCall: Calls.sol:461: a tuple assignment to two targets that are not stack locals
unsupported tupleStoragePointerFromConditional: Calls.sol:468: a tuple assignment to two targets that are not stack locals
unsupported tupleStorageArrayFromCall: Calls.sol:482: a tuple assignment to two targets that are not stack locals
unsupported tupleCallTargetBase: Calls.sol:489: tupleTokenPointer().value: a tuple's target with an effect
unsupported tupleTargetIndicesSideEffects: Calls.sol:505: xs[i++]: a tuple's target with an effect
unsupported tupleStorageIndexBoundBeforeStores: Calls.sol:515: tupleLeft[0]: a tuple's target that reads tupleLeft, another
skipped tryCalleeGet: Calls.sol:574: tagged `@custom:key skip`
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.Calls.report)

/-! Each obligation as solkey states it, `Solkey.Taclets.Calls.f.problem`, an
entry of `Solkey.Taclets.Calls.problems` (`Frontend/Problems.lean`); not compiled:
the scoped `sol_prove` reads an obligation by its value. -/

/-- info: 65 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Calls decl
