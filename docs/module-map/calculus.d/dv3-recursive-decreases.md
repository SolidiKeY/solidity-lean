| `Calculus/TotalRecursion/Basic.lean` | Groups of (mutually) recursive functions with contracts and lexicographic measures (`RecGroup`), their unrolled calls (`callBody`), the `weight` that numbers measure values, and the obligations `Decreases` (over runs) and `Measured` (diamond contracts, bodies `Unbounded`). |
| `Calculus/TotalRecursion/Unroll.lean` | `weight` is monotone in the lexicographic order; induction over the unrolling of a group (`unroll_induct`). |
| `Calculus/TotalRecursion/Transfer.lean` | A run on divergent bottom frames that returns is the run on exhausted ones (`Unbounded.returns`). |
| `Calculus/TotalRecursion/Sound.lean` | Soundness of both obligations: the call returns with its contract (`Decreases.returns`, `Measured.returns`, `returns_call`). |
| `Calculus/TotalRecursion/Goal.lean` | Proof of `Solidity.Goals.recursiveDecreases`. |
| `Calculus/TotalRecursion/Frames.lean` | Using a group: its frames read off a source call (`rec_frame%`), the strategy on a frame's goal (`at_literals`), the use rule (`RecGroup.Measured.contract`) and refusal (`RecGroup.refused`). |
