# Complete staged-state active-memory write/read

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowReference/ActiveStateMemory.lean` | Lifts evaluated active-memory write/read through the complete staged state. Exact update and error laws retain arbitrary pending values, all nonheap core fields and history. Local reachability supplies active availability and registry preservation. Source compatibility retains the existing local heap representation and operand projection hypotheses, separately from unconditional staged updates. |
| `Examples/Lowering/Total/OperationOverflowReference/ActiveStateMemory.lean` | Complete-state controls for a nonprojectable wide pending value, aliased read-after-write, first-operation failure and read failure retaining the completed write. Additional controls distinguish absence from a reached empty heap and compare initialized Source execution while retaining arbitrary history. |

This bounded checkpoint does not provide general pending-state correspondence,
recursive copying, evaluator composition or the complete `lowerLoopsCorrect` proof.
Element-copy and field-copy deliveries remain inputs to later recursive composition.
