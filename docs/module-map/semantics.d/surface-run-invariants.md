| Module | What it defines |
|---|---|
| `Correctness/Surface/Invariants.lean` | Every surface run keeps the storage invariants of `Typing/HeredRun.lean`, at a normal end and at every jump (`RunInv.XKeeps`, `XStmt.keeps_all`, `XProg.runTop_all`; canonical, tight and bounded: `XProg.runTop_canon`, `XProg.runTop_tight`, `XProg.runTop_bnd`), and one with `XProg.asserts` false (as in `Stmt.asserts`, a recursive call counts as an `assert`) never ends in `panic` (`XProg.runTop_noPanic`). Independent of the loop lowering. |
