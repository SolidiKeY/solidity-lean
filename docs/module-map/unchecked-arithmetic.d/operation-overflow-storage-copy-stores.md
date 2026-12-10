# Recursive storage stores

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowStorageCopyStores.lean` | Defines the staged storage store and cleanup operations by Source fuel. The cleanup, byte-write, and byte/string data-store laws preserve related storage and heaps. The complete store dispatch correspondence remains open. |
| `Examples/Lowering/Total/OperationOverflowStorageCopyStores.lean` | Checks successful shrinking, partial writes and clears on timeout, and the same-path reference no-op. |
