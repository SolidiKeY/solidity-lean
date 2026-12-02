| `Correctness/Elab/KernelAssembly.lean` | Assemble arm stability and transfer the measured equations and induction to the public elaborator. |
| `Examples/ElabTotal/KernelAssembly.lean` | Recover the public call equation and the fixed-point equation of the measured knot. |

The transfer takes rank stability and the two public equality proofs from the production swap. Its conclusion uses the original total-kernel goal and the existing helper laws.
