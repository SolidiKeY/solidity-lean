# Active heap-space writes and reads

| Module | Status |
| --- | --- |
| `Examples/Lowering/Total/OperationOverflowActiveMemory.lean` | Checked controls cover shared addresses in distinct spaces, failure order, preservation of a successful write after a dangling read, and restoration of the saved caller. |
