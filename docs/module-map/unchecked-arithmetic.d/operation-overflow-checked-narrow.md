### Checked integer results at the declared width

[OperationOverflowCheckedNarrow.lean (deleted; no longer checked)](../../../Solidity/Correctness/Lowering/Total/OperationOverflowCheckedNarrow.lean)
relates retained native results to original Source checked arithmetic. Success
keeps the original integer exactly when it fits the declared width. Native
arithmetic failure, zero division, and a successful native result outside the
declared range follow the original Source result on projection. The staged
capture or write, check placement and installed annotation policy are separate
parts of the execution.
