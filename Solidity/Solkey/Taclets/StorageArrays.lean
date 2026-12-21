import Solidity.Frontend.Problems
import Solidity.Calculus.Surface

/-! solkey's `taclets/StorageArrays.sol`, imported from solc's AST (`docs/solkey-migration.md`,
"The taclets/ snapshot"; `testing` keeps a specified function's clauses for
`spec[N]{f}`): what the import made of each function, then its obligations,
unsupported ones having none.  The fixture is generated (`scripts/ci/taclets-fixtures.mjs`). -/

run_cmd discard <| IO.Process.run { cmd := "node", args := #["scripts/ci/taclets-fixtures.mjs", "StorageArrays"] }
solc_import "../../../tests/migration/solkey-taclets/ast/StorageArrays.ast.json" hash 0xff6e2a203dfb4005 as Solkey.Taclets.StorageArrays testing

/--
info: 216 functions (138 diamond, 72 box, 0 skip, 1 specified, 5 internal): 185 elaborated, 0 skipped, 0 excluded, 31 unsupported
unsupported storageMatrixCopyLongerIntoShorter: StorageArrays.sol:1010: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported storageMatrixCopyShortIntoLonger: StorageArrays.sol:1033: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported storageMatrixCopyShorterIntoLonger: StorageArrays.sol:1053: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported storageMatrixPopPushDanglingRowReappears: StorageArrays.sol:1093: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported mappingMatrixCopyShorterIntoLonger: StorageArrays.sol:1162: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported mappingMatrixPopPushFreshRow: StorageArrays.sol:1179: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported basketArrayPopPushFreshElement: StorageArrays.sol:1411: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported basketArrayDeleteThenPushReadsZero: StorageArrays.sol:1439: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported nestedStructArrayDeleteThenPushReadsZero: StorageArrays.sol:1495: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported nestedStructArrayPopPushReadsZero: StorageArrays.sol:1510: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported nestedStructArrayElementDeleteReadsZero: StorageArrays.sol:1523: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported nestedStructArrayCopyShorterIntoLonger: StorageArrays.sol:1538: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported nestedStructArrayCopyLongerIntoShorter: StorageArrays.sol:1559: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported storagePushDelete: StorageArrays.sol:1864: values.push(…): the callee is not a function value
unsupported storagePushDeleteUnfoldReceiver: StorageArrays.sol:1886: a member of a pushed element (`x.push().f`) other than an assignment's left-hand side of a constant or a declaration's whole initial value: hoisting the push would change solc's order of evaluation
unsupported storageRecursiveCopyDisjoint: StorageArrays.sol:2323: it reads the state variable `nodeSpare`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopySelf: StorageArrays.sol:2333: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopySibling: StorageArrays.sol:2342: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyFromSiblingChild: StorageArrays.sol:2353: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported nodeKidsRef: StorageArrays.sol:2365: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyCallReceiver: StorageArrays.sol:2374: it reads the state variable `nodeSpare`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyFromOwnChild: StorageArrays.sol:2416: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyFromOwnChildMember: StorageArrays.sol:2430: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyFromOwnChildArray: StorageArrays.sol:2438: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyFromOwnChildAnyKidLength: StorageArrays.sol:2453: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyFromOwnChildPreservesLaterMember: StorageArrays.sol:2464: it reads the state variable `chainRoot`: struct `Chain` (line 16) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyFromOwnChildLaterMember: StorageArrays.sol:2473: it reads the state variable `chainRoot`: struct `Chain` (line 16) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyIntoOwnChildIndex: StorageArrays.sol:2488: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyIntoOwnChildMember: StorageArrays.sol:2497: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyIntoOwnChildPush: StorageArrays.sol:2506: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
unsupported storageRecursiveCopyIntoOwnChildUnlessApart: StorageArrays.sol:2515: it reads the state variable `nodeTree`: struct `Node` (line 15) is recursive through an array: the struct table is well-founded by rank (`structDef_rank_lt`), so no struct contains itself
-/
#guard_msgs in
#eval IO.println (Solidity.Frontend.ImportRow.summary Solkey.Taclets.StorageArrays.report)

/-- info: 180 obligations declared scoped -/
#guard_msgs in
solc_scoped_problems Solkey.Taclets.StorageArrays decl
