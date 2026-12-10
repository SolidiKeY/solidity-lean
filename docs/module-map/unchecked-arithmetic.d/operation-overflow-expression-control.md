### Staged conditional and short-circuit expressions

`OperationOverflowExpressionControl` compares conditional and logical
expressions with their actual `Source.evalE` branches. The calldata guard and
zero-fuel halt keep their ordering. The condition or left operand executes
first. An unselected branch or short-circuited right operand is skipped. Logical
selection reads the native staged scalar key when narrowing is still pending.
