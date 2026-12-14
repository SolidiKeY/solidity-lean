| `Correctness/Elab/HoistSliceIndexCongruence.lean` | Callback agreement for the direct and held branches of the slice index. |
| `Examples/ElabTotal/HoistSliceIndexCongruence.lean` | A refused declaration on the direct branch and a guarded declaration on the held branch. |

The agreement proof records the successful index hoist and the exact callback requests. The final addition uses either the directly readable index or the fresh name whose index declaration succeeded. The comparison preserves the existing bound check and its failure-data behavior. The Hoist stability proof still needs the applicable V3 decreases.
