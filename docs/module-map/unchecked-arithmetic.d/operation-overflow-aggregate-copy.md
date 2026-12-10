# Storage array and struct copy dispatch

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowAggregateCopy.lean` | Composes the fixed array, dynamic array, and struct branches of Source's storage copy with related traversal results. The dynamic case uses the effective length. Each branch retains the traversal's reached state and first failure. |
| `Examples/Lowering/Total/OperationOverflowAggregateCopy.lean` | Checks residual fuel, the first index, staged length and type-error precedence, and state retained on a failed field traversal. |
