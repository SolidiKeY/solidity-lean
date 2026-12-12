# Complete storage-store correspondence

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowStorageStoreCorrespondence.lean` | Relates all four staged store operations to actual Source by mutual fuel induction. The memory and storage reference branches consume related heap and copy results. The staged executable retains unavailable observations separately. |
| `Examples/Lowering/Total/OperationOverflowStorageStoreCorrespondence.lean` | Checks a real storage-reference copy whose destination shrinks while the source stays unchanged. |
