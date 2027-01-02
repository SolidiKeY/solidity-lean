| `Examples/Stress/HashedTimelock.lean` | Stress test: an atomic-swap escrow through `solc_import`; its constructor, `refund`, `setPaused`, `setGuardian` and `isRefundable` against their source clauses. |
| `Examples/Stress/HashedTimelock/AnyId.lean` | `open` of a changed contract, whose swap id is an argument instead of a hash. |
| `Examples/Stress/HashedTimelock/Blockers.lean` | Obstacles around `open`, `claim`, `getSwap` and payment clauses, checked on small programs; remarks it does not check are marked. |
| `Examples/Stress/HashedTimelock/Runs.lean` | A box theorem over `old` read on a run; `refund` settles at most one open swap, by its sender after the deadline; `setPaused` and `setGuardian` settle none. No other function is covered. |
| `Examples/Stress/HashedTimelock/GrownCall.lean` | `sol_call`: a value-returning call whose body allocates read by a contract (`holds_callGrown`), and the grown heap dropped from the goal (`grow_valid`). |
| `Examples/Stress/HashedTimelock/Claim.lean` | `claim` against its source clauses, its hash call read by `sol_call`; the preimage's match is not stated. |
| `Examples/Stress/HashedTimelock/Settled.lean` | Over any sequence of `claim`, `refund`, `setPaused` and `setGuardian`, an open swap is settled by at most one call, by the right party on the right side of the deadline, and keeps its status. |
| `Examples/Stress/HashedTimelock/AnyIdGuards.lean` | The totals, deadline bounds and guards of `open` in the changed contract of `AnyId.lean`. |
| `Examples/Stress/HashedTimelock/SettledRuns.lean` | Five concrete runs on one swap: a claim in time with the right and with a wrong preimage, a claim at the deadline, and a refund just before and at it. |
