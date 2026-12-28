| `Correctness/Elab/KnotStable/StmtDecreases/Data.lean` | Callback bounds for revert data (`revertData_below`) and computed require reasons (`requireHeld_below`), including generated memory declarations and reuse of a named memory path. |
| `Correctness/Elab/KnotStable/StmtDecreases/AnyHoist.lean` | Potential inequalities for the callbacks of selected statement forms (`anyHoist`), arbitrary transfer argument lists and lowered loops. |
| `Correctness/Elab/KnotStable/StmtDecreases/Settled.lean` | The `settled` predicate and exclusion of a top-level call in successful hoist results. |
| `Correctness/Elab/KnotStable/StmtDecreases/ArgCount.lean` | Bounds on argument counts after preparation and on size growth through list traversals. |
| `Correctness/Elab/KnotStable/StmtDecreases/Value.lean` | Callback bounds for the top-hoist path and the declaration final arm with a non-call initializer. |
| `Correctness/Elab/KnotStable/StmtDecreases/Call.lean` | Callback bounds for statement final arms that bind call results, including generated memory-dispatch statements. |
| `Correctness/Elab/KnotStable/StmtDecreases/Assign.lean` | Statement decreases of `T x = r;` at a value type (`anyDecl`) and of `l = r;` (`anyAssign`) at a potential in `Nat`, from inequalities at the prepared operands and at the calls that hoisting may leave. |
| `Correctness/Elab/KnotStable/StmtDecreases/Tuple.lean` | Callback bounds for the tuple arm at a literal tuple (`tuple_literal`): the component statements that `Component` lists. |
