| `Examples/Stress/HashedTimelock.lean` | Stress test: an atomic-swap escrow through `solc_import`; its constructor, `refund`, `setPaused`, `setGuardian` and `isRefundable` against their source clauses. |
| `Examples/Stress/HashedTimelock/AnyId.lean` | `open` of a changed contract, whose swap id is an argument instead of a hash. |
| `Examples/Stress/HashedTimelock/Blockers.lean` | Obstacles around `open`, `claim`, `getSwap` and payment clauses, checked on small programs; remarks it does not check are marked. |
| `Examples/Stress/HashedTimelock/Runs.lean` | A box theorem over `old` read on a run; `refund` settles at most one open swap, by its sender after the deadline; `setPaused` and `setGuardian` settle none. No other function is covered. |
| `Examples/Stress/HashedTimelock/GrownCall.lean` | `sol_call`: a value-returning call whose body allocates read by a contract (`holds_callGrown`), and the grown heap dropped from the goal (`grow_valid`). |
