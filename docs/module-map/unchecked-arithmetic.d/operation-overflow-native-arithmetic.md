### Native arithmetic over evaluated staged operands

[OperationOverflowNativeArithmetic.lean (deleted; no longer checked)](../../../Solidity/Correctness/Lowering/Total/OperationOverflowNativeArithmetic.lean)
executes the existing binary, unary, increment and shift operands at their native
256-bit width. Original operands widen from their intrinsic bounds. Pending
operands retain their mathematical value when it fits the native signed range.
The complete state survives success, the original arithmetic halt, or unavailable
transport. A successful wide value remains available for capture, write and
later validation at the declared width. Production guard selection and placement
belong to the enclosing evaluator.
