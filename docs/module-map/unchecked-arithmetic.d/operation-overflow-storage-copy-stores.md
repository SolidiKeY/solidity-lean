# Recursive storage stores

| Module | Status |
| --- | --- |
| Correctness/Lowering/Total/OperationOverflowStorageCopyStores.lean (deleted; no longer checked) | Defines the staged storage store and cleanup operations by Source fuel. The cleanup and byte-write laws preserve related storage and heaps; `OperationOverflowStorageStoreCorrespondence.lean` proves the full store dispatch from them. |
| `Examples/Lowering/Total/OperationOverflowStorageCopyStores.lean` | Checks successful shrinking, partial writes and clears on timeout, and the same-path reference no-op. |
