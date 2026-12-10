# Allocated references for storage copies

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowAllocMemoryRef.lean` | Relates staged reference allocation to actual Source execution. Both update the heap before checking the reference type, including on failure. Inactive heap spaces stay intact. |
| `Examples/Lowering/Total/OperationOverflowAllocMemoryRef.lean` | Checks the returned address for memory bytes and the retained allocation when storage bytes fail the memory reference check. |
