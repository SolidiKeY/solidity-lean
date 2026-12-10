### Staged assignment expressions

`OperationOverflowExpressionAssignment` checks the library calldata guard and
then evaluates the right-hand side before the destination. It extracts the
value in the reached state after destination evaluation, writes once through
the typed location, and returns that value. Its equivalence to the assignment
branch of `Source.evalE` keeps exact predecessor fuel and Source errors, with
only the preceding expression calls supplied by the enclosing induction.
