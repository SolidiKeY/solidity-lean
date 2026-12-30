| `Correctness/Elab/KnotStable/StmtDecreases/Data.lean` | Callback bounds for revert data (`revertData_below`) and computed require reasons (`requireHeld_below`), including generated memory declarations and reuse of a named memory path. |
| `Correctness/Elab/KnotStable/StmtDecreases/AnyHoist.lean` | Potential inequalities for the callbacks of selected statement forms (`anyHoist`), arbitrary transfer argument lists and lowered loops. |
| `Correctness/Elab/KnotStable/StmtDecreases/Settled.lean` | The `settled` predicate and exclusion of a top-level call in successful hoist results. |
| `Correctness/Elab/KnotStable/StmtDecreases/ArgCount.lean` | Bounds on argument counts after preparation and on size growth through list traversals. |
| `Correctness/Elab/KnotStable/StmtDecreases/Value.lean` | Callback bounds for the top-hoist path and the declaration final arm with a non-call initializer. |
| `Correctness/Elab/KnotStable/StmtDecreases/Call.lean` | Callback bounds for statement final arms that bind call results, including generated memory-dispatch statements. |
| `Correctness/Elab/KnotStable/StmtDecreases/Assign.lean` | Reduces selected declaration and assignment decreases to strict potential inequalities on the relevant callbacks, under the stated hoist-output premise. |
| `Correctness/Elab/KnotStable/StmtDecreases/Tuple.lean` | Callback certificate for the tuple-of-values final arm, including direct assignments, captures and evaluation of effectful omitted components. |
| `Correctness/Elab/KnotStable/StmtDecreases/CustomError.lean` | Custom-revert preparation bound given a final-arm certificate. |
| `Correctness/Elab/KnotStable/StmtDecreases/PushWrap.lean` | Reduces unchecked push arithmetic decreases to inequalities on generated capture and push statements. |
| `Correctness/Elab/KnotStable/StmtDecreases/ValueCall.lean` | Reduces gas-forwarding send decreases to inequalities on hoists, eligible receive calls, and outcome assignments, under `Within`. |
| `Correctness/Elab/KnotStable/StmtDecreases/WrapAssign.lean` | Reduces compound-assignment decreases to hoist inequalities and the assignment bound for the selected rewrite, under `Within`. |
| `Correctness/Elab/KnotStable/StmtDecreases/RefDecl.lean` | `anyMemoryDecl` and `anyStorageDecl`: `T memory x = r;` but at the type `#sliceBase`, and `T storage x = r;`, from inequalities at the prepared right-hand side and at the calls that hoisting may leave. |
| `Correctness/Elab/KnotStable/StmtDecreases/TupleCall.lean` | Certificates of the tuple arm at a call or a conditional: the requests that `TupleCallBelow` and `TupleDispatch` list. |
| `Correctness/Elab/KnotStable/StmtDecreases/TupleAssign.lean` | `anyTupleAssign` and `anyTupleDecl`: a tuple assigned or declared from a right-hand side that production does not decode, from the inequalities of `TupleBelow`. |
| `Correctness/Elab/KnotStable/StmtDecreases/Decode.lean` | `anyTupleDecodeAssign` and `anyTupleDecodeDecl`: a tuple assigned or declared from `abi.decode(d, (T, U))`, from inequalities at the statements written for it. |
| `Correctness/Elab/KnotStable/StmtDecreases/Slice.lean` | `anySliceBase`, `anySliceDecodeAssign` and `anySliceDecodeDecl`: the base of a calldata slice, and a tuple from `abi.decode(b[i:j], (T, U))`. |
| `Correctness/Elab/KnotStable/StmtDecreases/CallStmt.lean` | `anyNamedCall` and `anyValueCall`: `f(as);` through a name or a function value, from the inequalities of `CallStmtBelow`, at outputs of the measured knot `Within` a relation. |
| `Correctness/Elab/KnotStable/StmtDecreases/Evaluated.lean` | `anyEvaluated`: a builtin called as a statement; `callee_cases` splits the callees of a call statement by their treatment. |
| `Correctness/Elab/KnotStable/StmtDecreases/Encode.lean` | `anyRevertData`: `revert E(args);`, also where a reference is encoded, from inequalities at the statements that runs of the encoder issue (`ErrorData`), at outputs of the measured knot `Within` a relation and a set `S` that admits its calls. |
| `Correctness/Elab/KnotStable/StmtDecreases/PushPop.lean` | `anyMember`: `e.push();`, `e.push(a);` and `e.pop();` on every receiver, at any number of arguments. |
| `Correctness/Elab/KnotStable/StmtDecreases/RequireError.lean` | `anyRequireErr`, `anyRequireCall` and `anyRevertErr`: `require(c, E(args));` at a declared and an undeclared error, and `revert E(args);` where no reference is encoded. |
| `Correctness/Elab/KnotStable/StmtDecreases/Encoded.lean` | The statements that the encoder of `Encode` issues are declarations, assignments and loops (`Issues`, `written`). |
