| `Correctness/Elab/KnotStable/ShortCircuitPotential.lean` | Exact weighted expression potential and structural bounds for the actual short-circuit body, with an algebraic local budget corollary. |
| `Examples/ElabTotal/ShortCircuitPotential.lean` | Nonzero operand controls for both short-circuit tests, nested assignment traversal, enclosing blocks and reserve instantiation. |

These component bounds reuse the V2 loop-count/height result. They do not select
rankV3 weights or prove actual captured-output invariants, reached-site transport,
callback decreases, global rank, stability or kernel assembly.
