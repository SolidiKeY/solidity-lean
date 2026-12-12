### Staged operand and argument order

`OperationOverflowExpressionOrder` compares staged pairs and argument lists
with `Source.evalPair`, `Source.evalArgs` and `Source.evalArgsRev`. It preserves
legacy and viaIR execution order, typed result positions, residual fuel and the
state reached before the first error. The enclosing evaluator supplies the
predecessor expression correspondence.
