### Staged scalar and rational comparisons

`OperationOverflowExpressionComparison` relates the staged comparison branches
to `Source.evalE`. Pair evaluation follows the pipeline, and extraction follows
left-to-right order once both raw values are available. Scalar comparisons use
the native staged keys. Rational comparisons use Source's exact cross products.
The proofs retain the first error and the actual reached state.
