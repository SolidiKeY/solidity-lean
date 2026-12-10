# Storage-copy state correspondence

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowStorageCopyState.lean` | Relates effective storage reads and the active heap across the states reached while copying. Typed reads preserve both states. Allocation, including allocation before a rejected reference type, preserves the correspondence. |
| `Examples/Lowering/Total/OperationOverflowStorageCopyState.lean` | Checks distinct persistent and transient reads after allocation failure, and distinguishes an unprojectable pending value from an absent cell. |
