### Arithmetic operand evaluation

[OperationOverflowArithmeticOperands.lean (deleted; no longer checked)](../../../Solidity/Correctness/Lowering/Total/OperationOverflowArithmeticOperands.lean)
connects the original Source unary, non-short-circuit binary and shift branches
to an already-evaluated staged operation. It retains Source's library calldata
restriction, predecessor fuel, pipeline-specific pair order and operand positions.
A shift interprets the amount before extracting the base. The arithmetic
continuation runs only after successful operand extraction. The proof uses the
prior expression and arithmetic correspondence obligations at their local
induction boundaries.
