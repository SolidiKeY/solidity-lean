| `Correctness/Elab/HoistPowerCongruence.lean` | Callback agreement for the unsigned power rewrite and its ordinary binary fallback. |
| `Examples/ElabTotal/HoistPowerCongruence.lean` | A statement producer that refuses the wrong loop count checks the generated body. |

`hoistWith_pow_agree` exposes the two operands, the ordinary binary fallback and the statement callback after a successful two-operand capture. The guarded power body has one syntactic loop. Its callback still needs a concrete V3 decrease.
