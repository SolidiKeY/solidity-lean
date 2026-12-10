# Storage-copy write correspondence

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowStorageCopyWrites.lean` | Relates the staged set, clear and typed write operations to Source. Earlier storage state is preserved on failure, and writes preserve related effective storage and the active heap. |
| `Examples/Lowering/Total/OperationOverflowStorageCopyWrites.lean` | Checks default values on clear, persistent and transient storage separation, address isolation, and type-error precedence over static rejection. |
