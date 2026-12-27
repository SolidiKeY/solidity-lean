| Module | What it defines |
|---|---|
| `Semantics/Surface/Weaken.lean` | Surface programs placed under more locals along a thinning (`XStmt.wk`, `XProg.wk`), as the embedding of intrinsic ones is (`Prog.surface_wk`). From a lifted state the weakened program ends as the original, loops included, its state lifted and the dropped locals kept (`XStmt.run_wk`, `XProg.run_wk`; one end at a time, `XProg.run_wk_normal`, `run_wk_jump`, `run_wk_halt`), and a body run as a whole is the lifted run (`XProg.runTop_wk`). Nothing about the lowering. |
