| Module | What it defines |
|---|---|
| `Examples/Semantics/Surface/LoweredInvariant.lean` | The invariant of a lowered `for`/`while`, checked on four loops (`break`, `return`, `continue`, a condition with an effect): the weakened source invariant fails at a reached head after `break`, `return` or an effectful false condition; `go → I` holds at every head, but what it gives at the exit holds of every state (`goInv_exit`); `exitInv`, which adds what holds at each exit, gives the postcondition (`Checked.exitInv_post`). Not `do … while`, and no rule or lowering changes. |
