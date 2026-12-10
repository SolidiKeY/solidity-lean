# Storage-copy element dispatch

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowCopyElementEntry.lean` | Mirrors Source's timeout, scalar lookup, and reference dispatch. Relates allocation to actual Source execution in the reached child state, including the heap retained on a reference type error. The recursive child evaluator supplies its own correspondence. |
| `Examples/Lowering/Total/OperationOverflowCopyElementEntry.lean` | Checks an effective staged cell, residual fuel and allocation order, an early child halt, and retained allocation on a type error. |
