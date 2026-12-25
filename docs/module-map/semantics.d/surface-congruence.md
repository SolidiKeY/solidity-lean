| Module | What it defines |
|---|---|
| `Semantics/Surface/Congruence.lean` | Congruence of the surface run: parts with equal runs from every state may replace each other in `if`, a block, `for`/`while`, `do … while` and a sequence, and in `XProg.runTop` (`SurfaceCongr.ite`, `block`, `loop`, `doWhile`, `cons`, `runTop`); at any depth by `SurfaceCongr.ProgSwap` (`ProgSwap.run_eq`, `ProgSwap.runTop_eq`). The type of a program fixes its pushed locals (`progExt_eq`), so they need no premise. Conditions stay the same; nothing about the lowering or the run with fuel. |
