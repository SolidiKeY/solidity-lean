### Signed narrowing capture

[OperationOverflowNarrowCapture.lean (deleted; no longer checked)](../../../Solidity/Correctness/Lowering/Total/OperationOverflowNarrowCapture.lean)
proves that the signed producer captures the operand once and emits lower and
upper bounds on that fresh local. Both bounds are valid native signed literals.
The emitted condition checks the mathematical interval of the reached value.
Its mode and failure-data flag retain the production revert, assertion, encoded
panic, or exhaustion. Source annotation association and catch behavior remain
separate proof obligations.
