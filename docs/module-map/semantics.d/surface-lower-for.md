| Module | What it defines |
|---|---|
| `Semantics/Surface/LowerCorrect/For.lean` | The `for`/`while` case of the loop lowering's simulation (`XLower.forCase : ForCase C`), the body's simulation a hypothesis: the source and lowered loops halt alike, divergence included, or end in related states (`forLoop_rel`), which are in `Sim` once both loops are left (`ForRel.leave`, `forRel_sim`). |
| `Semantics/Surface/LowerCorrect/For/Turn.lean` | One source turn of `for` against one lowered turn: the relation at the loop head (`XLower.ForRel`), kept by a turn (`forTurn_rel`), with the update run (`forRel_update`) or skipped (`forRel_skip`). |
