| `Correctness/Elab/HoistBasicCongruence.lean` | Callback agreement for field and index access, increment/decrement, array allocation, named construction and modular arithmetic. |
| `Examples/ElabTotal/HoistBasicCongruence.lean` | Guards on the original operands, generated call and both modular callback schedules. |

The comparisons retain the compiler's checks and refusal paths. Named construction compares the call with arguments in declaration order. Modular arithmetic compares the forward argument list or the modulus and reversed operands. These lemmas provide agreement at the named callbacks for the later V3 stability proof.
