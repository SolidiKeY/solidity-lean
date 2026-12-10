# Recursive storage copying

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowRecursiveStorageCopy.lean` | Defines the staged storage data, element, indexed and field operations together by Source fuel. The successor laws compose element, field and allocation results while retaining both reached states. Complete Source data correspondence remains part of the recursive proof. |
| `Examples/Lowering/Total/OperationOverflowRecursiveStorageCopy.lean` | Checks that an earlier allocation survives an unavailable child or timeout in nested array and heterogeneous field copies. |
