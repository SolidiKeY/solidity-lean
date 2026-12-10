# Active heap-space writes and reads

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowActiveMemory.lean` | Lifts actual Source write/read correspondence for ordinary related heaps to the active space. Preserves inactive heap lookups, complete nonheap Source state, and registry reachability. Restoring the immediate caller removes the active child entries and preserves the allocation counter and other spaces. |
| `Examples/Lowering/Total/OperationOverflowActiveMemory.lean` | Checked controls cover shared addresses in distinct spaces, failure order, preservation of a successful write after a dangling read, and restoration of the saved caller. |
