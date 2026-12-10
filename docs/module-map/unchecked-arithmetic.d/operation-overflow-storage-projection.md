### Effective storage projection

`OperationOverflowReference.StorageProjection` materializes each effective typed
storage cell and proves exact agreement at every path. An unrepresentable
visible value prevents projection, and a clearing remains an absent raw cell.
Shadowed entries stay in the staged value. Callers must still project each
snapshot independently when translating the raw undo journal.
