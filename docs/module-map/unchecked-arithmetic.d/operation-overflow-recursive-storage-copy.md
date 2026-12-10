# Recursive storage copying

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowRecursiveStorageCopy.lean` | Defines the staged storage data, element, indexed and field operations together by Source fuel. One induction proves all four Source copy operations at the same fuel, with related results and reached storage and active heaps. |
| `Examples/Lowering/Total/OperationOverflowRecursiveStorageCopy.lean` | Checks that an earlier allocation survives an unavailable child or timeout in nested array and heterogeneous field copies, and checks successful allocation in both executions. |
