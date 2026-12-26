| Module | What it defines |
|---|---|
| `Semantics/Surface/LowerCorrect/Accepts.lean` | The typed loop lowering refuses exactly the stray jumps: `XProg.strayJump` says that a `break` or `continue` is outside every loop, `XProg.lowerLoops` succeeds iff it is false (`XProg.lowerLoops_ok_iff`), and an error is one of the two refusal texts (`XProg.lowerLoops_error`). Inside a loop every statement and sequence lowers (`XStmt.lower_ok_of_loop`, `XProg.lower_ok_of_loop`). Nothing about runs. |
