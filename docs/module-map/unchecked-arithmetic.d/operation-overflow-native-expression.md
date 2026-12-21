### Native-width Source arithmetic branches

[OperationOverflowNativeExpression.lean (deleted; no longer checked)](../../../Solidity/Correctness/Lowering/Total/OperationOverflowNativeExpression.lean)
uses the concrete staged arithmetic operation in the ordinary Source unary,
non-short-circuit binary and shift expression branches. At the original native
integer width, both signednesses have exact agreement with Source once the
predecessor expressions agree. Pending operands that represent an original value
retain that value during transport. The result relation covers the actual success
or halt and each reached state. Association with installed guards and later checks
at narrower widths belongs to the enclosing evaluator.
