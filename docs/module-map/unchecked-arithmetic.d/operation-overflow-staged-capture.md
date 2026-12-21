### Staged integer capture

[OperationOverflowStagedCapture.lean (deleted; no longer checked)](../../../Solidity/Correctness/Lowering/Total/OperationOverflowStagedCapture.lean)
places the evaluated value in a fresh slot in the active synthetic context.
The history retains the preceding state and the actual reached capture, while
the rest of the core and earlier snapshots stay intact. The narrow receipt
reads the new slot and carries the native value when available. Preparation
failure skips the capture. Expression association, heterogeneous conversion,
guard execution, and call cleanup are separate evaluator obligations.
