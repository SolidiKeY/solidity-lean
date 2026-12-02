| `Correctness/Elab/HoistBranchCongruence.lean` | Callback agreement for short-circuit boolean operators and conditional hoisting. |
| `Examples/ElabTotal/HoistBranchCongruence.lean` | Guarded statement producers check the generated boolean and conditional bodies. |

`hoistWith_shortCircuit_agree` exposes the left operand and the guarded assignment of the right operand. `hoistWith_conditional_agree` exposes the condition, both branch probes and the exact generated statement-list forms. The effectful reference path uses separate callbacks for the destination declaration and the branch copies. Both lemmas retain the successful condition or operand run at the generated sites. The Hoist stability proof still needs the actual V3 decrease at every reached callback.
