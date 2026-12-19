# Active heap write/read on complete staged states

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowReference/ActiveStateMemory.lean` | Lifts the active-space write/read into a complete `StageState` through `spaces`/`setSpaces`, on already evaluated operands. Exact returned state for any input whose active heap is present, pending values and history included; a failed write returns the unchanged state, a failed read keeps the write and its exact error; absence of the active heap stays `none`. Active identity, allocation counter, inactive heaps and reachability come from the registry laws, and active-heap availability from `HeapSpaceReachable`. The Source compatibility lemma keeps exactly the premises of `writeReadActive_source`. Partial checkpoint: no evaluator, halt interpretation or production interface. |
| `Examples/Lowering/Total/OperationOverflowReference/ActiveStateMemory.lean` | Complete-state controls: a pending wide value written and read back through the alias with the saved space unchanged, first-operation failure returning the input, a read failure retaining the completed write, and an absent active heap. |
