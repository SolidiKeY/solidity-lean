| `Correctness/Elab/HoistViewCongruence.lean` | Callback agreement for the shifted-byte expression and slice length, subscript and decode requests. |
| `Examples/ElabTotal/HoistViewCongruence.lean` | Refused descriptor openings and a guarded byte-hoisting callback. |

The three slice lemmas share the closed statement arm's opening and prelude. `sliceDecodeOpen_origin` recovers the fresh name and successful pure opening so consumers can apply the existing slice request bounds. `hoistWith_bytesIndex_agree` retains the operand and capture outputs at the shifted-byte callback. These are run-level comparisons. The Hoist stability proof still needs the applicable V3 decreases.
