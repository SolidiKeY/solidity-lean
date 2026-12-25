| Module | What it defines |
|---|---|
| `Semantics/Surface/RunFuel.lean` | The surface run with each loop entered at most `n` iterations (`XStmt.runF`, `XProg.runF`, `XProg.runTopF`): at every fuel it is `diverge` or the typed run's outcome (`XStmt.runF_approx`, `XProg.runF_approx`, `XProg.runTopF_approx`), so an outcome other than `diverge` is the typed run's (`XStmt.run_of_runF`, `XProg.run_of_runF`, `XProg.runTop_of_runTopF`). |
| `Examples/Semantics/Surface/Fuel.lean` | Fixed programs run by the kernel at fuel 8, source and lowering with the same written-out result: `break`, `continue` and `return` in `for` and `do … while`, a `break` in a nested loop, a revert, a failed assertion, and a loop not done at that fuel. Fixed inputs only, not `LowerLoopsCorrect`. |
