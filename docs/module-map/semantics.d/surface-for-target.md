| Module | What it defines |
|---|---|
| `Semantics/Surface/LowerCorrect/ForTarget.lean` | The target half of the lowered `for`/`while`, the source run not involved: the lowered iteration around any lowered body (`XLower.forLowered`, `forIter`) with the inversion of its lowering (`XStmt.lower_loop_iff`), the run of the flags' block as `TLoop.run` (`XLower.forBlock_run`), and the equations of one turn by case and by halt (`XLower.forTurn_run`, `forTurn_*`). The values of `flag` and `goOn` stay `evalT` results or hypotheses. |
