# Active heap write/read on complete staged states

| Module | Status |
| --- | --- |
| `Examples/Lowering/Total/OperationOverflowReference/ActiveStateMemory.lean` | Complete-state controls: a pending wide value written and read back through the alias with the saved space unchanged, first-operation failure returning the input, a read failure retaining the completed write, and an absent active heap. |
