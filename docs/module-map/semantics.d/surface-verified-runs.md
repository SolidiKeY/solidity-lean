| Module | What it defines |
|---|---|
| `Correctness/Surface/VerifiedRuns.lean` | What a modality over the lowered block of a surface body says of `XProg.runTop`, conditional on `LowerLoopsCorrect`: the box (`XProg.box_lowered_iff`: no panic, every normal end satisfies the postcondition), the diamond (`XProg.diamond_lowered_iff`: such a normal end, or exhaustion) and their validity from the empty context (`XProg.box_valid_iff`, `XProg.diamond_valid_iff`). `XProg.diamond_without_normal_end`: a valid diamond whose surface run is exhausted from every state. |
