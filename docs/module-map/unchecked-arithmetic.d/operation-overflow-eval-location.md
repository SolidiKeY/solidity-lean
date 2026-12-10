### Staged evaluation of location expressions

`OperationOverflowEvalLocation` composes the resolved-location operations in
`Source.evalLoc`. Zero fuel precedes every child call. Each successor uses
predecessor fuel and preserves operand order, the first failure and the state
reached by each child. The proof covers all location constructors with local
correspondence hypotheses for recursive expressions and mapping-key conversion.
The closed expression and mapping-key implementations must discharge those
hypotheses before full evaluator refinement.
