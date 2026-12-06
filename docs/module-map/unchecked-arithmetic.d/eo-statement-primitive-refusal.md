| Module | Purpose |
| --- | --- |
| `Correctness/Lowering/Total/ExecutionObservation/RecursiveRefusal/StatementPrimitive.lean` | Four forward transports for the published primitive and placeholder `StatementEdge` constructors. |
| `Examples/Lowering/Total/ExecutionObservation/RecursiveRefusal/StatementPrimitive.lean` | Executed primitive/converted and both placeholder pipeline controls, ordinary failure, normal completion and finite exhaustion. |

The exports in `Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal` are:

- `primitiveExpression`: preserves the expression shape, including declaration conversion and return evidence, and propagates the child at `path ++ [0]`.
- `primitiveConverted`: preserves the return/event/error shape and propagates the converted child before storage, encoding or reversion.
- `placeholderLegacy`: retains the actual continuation, successful state read, matching function-local frame and legacy pipeline selection.
- `placeholderViaIR`: additionally retains the successful `zeroInner` initialization and uses its resulting locals and world state for the modifier child.

Each export takes an actual child refusal at fuel `n` and proves the corresponding parent refusal at `n+1` with the identical receipt. Neither parent refusal nor an alternative observation is a premise. The placeholder controls retain distinct body and caller paths and use a true return local: legacy preserves it, whereas viaIR initializes it to false before refusal.

These are Source execution transport laws contributing to `Solidity.Goals.lowerLoopsCorrect`. They do not prove root reachability, the aggregate statement theorem, either direction of compiler `PassCorrect`, or external EVM behavior. Those remain the parent's obligations. The only import is the published statement traversal and its provenance/generic-law dependencies.
