| Module | Role |
| --- | --- |
| `Solidity/Correctness/Lowering/Total/ExecutionObservation/RecursiveRefusal/EdgeClosure.lean` | Edge-only length-indexed closure for actual aggregate evaluator edges, conditional on the explicitly named single-edge transport law. Derives identical root refusal, exact fuel accounting and strict bound, and packages the creating leaf and terminal run via existing receipt exports. |
| `Solidity/Examples/Lowering/Total/ExecutionObservation/RecursiveRefusal/EdgeClosure.lean` | Kernel controls for zero, one and two edges, exact receipt creation and terminal result, over arbitrary typed configurations. |

The caller supplies concrete single-edge transport; this helper does not establish
universal concrete propagation or `lowerLoopsCorrect`. The parent owns aggregate
assembly, operational witness reconciliation and the original loop/internal controls.
Paths store edges alone. Receipt identity imposes no equality of ancestor full states.
