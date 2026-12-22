import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/Calls.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "Calls"] }
solc_import "../../../tests/migration/solkey-taclets/ast/Calls.ast.json" hash 0xaa474f2dd7fc0c82 as Solkey.Taclets.Calls testing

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

/-- info: 65 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.Calls decl
