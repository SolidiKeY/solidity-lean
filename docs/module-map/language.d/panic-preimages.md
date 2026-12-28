| `Correctness/Panic/Preimages.lean` | Overview of the storage preimages of a panic-carrying run, its limits and axiom pins. |
| `Correctness/Panic/Preimages/Slots.lean` | `Listed` (every word that differs between two storages has its hash inputs among the slots) for the storage operations and the slots their observers list: `listed_write`, `listed_delete`, `listed_word`, `listed_pop`, `listed_push`. |
| `Correctness/Panic/Preimages/Good.lean` | `Good` (a completed panic-carrying step has its observer's result, and the observer lists what the step changed) for reads, storage (but `delete`) and memory operations and some single-statement steps. |
| `Correctness/Panic/Preimages/Replay.lean` | `Replay.program`: the current observer with the results of the panic-carrying run, panics erased to reverts; its own dispatch only for a caught call of the contract's own function, and enough turns for each loop that ends. |
| `Correctness/Panic/Preimages/Checks.lean` | `observer_misses`: the current observer misses a write to `m[1]` after a caught panic of the contract's own function. |
| `Correctness/Panic/Preimages/Success.lean` | `good_program`: a completed panic-carrying body lists the hash inputs of what it changed. |
| `Correctness/Panic/Preimages/Passes.lean` | `passes`, the storages a run goes through, also in failing callees and handlers; `passes_last`. |
