### Staged tuple, length and payable expressions

`OperationOverflowExpressionValues` compares these three staged branches with
`Source.evalE`. Tuples keep the forward typed argument order. Length evaluation
reads the reached staged reference and uses the declared result type. Payable
conversion preserves the address from an address or contract value and keeps
Source's error for other operands. Each proof retains the library calldata
guard, predecessor fuel, first error and actual reached state.
