| `Correctness/Elab/HoistSliceCopyCongruence.lean` | Callback agreement at the opened prelude and generated allocation and copy loop. |
| `Examples/ElabTotal/HoistSliceCopyCongruence.lean` | A declaration callback guarded by the direct view and copy wrapper forms. |

The allocation comparison uses the successfully synthesized element type, the chosen raw type, the captures and the element-copy block. It preserves the production refusals. The Hoist stability proof still needs the applicable V3 decreases.
