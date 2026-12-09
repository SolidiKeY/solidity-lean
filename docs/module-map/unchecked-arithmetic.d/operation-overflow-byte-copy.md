# Storage byte copying

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowByteCopy.lean` | Executes the staged storage-byte traversal with the same fuel, offset, first error, and result as Source on an embedded state. The staged traversal preserves the complete state, including pending data. It takes the already evaluated length. |
| `Examples/Lowering/Total/OperationOverflowByteCopy.lean` | Concrete storage writes and copies check byte order, a nonzero offset, timeout after the final byte, and a read error that precedes timeout. |
