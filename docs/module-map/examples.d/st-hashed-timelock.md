| `Examples/Stress/HashedTimelock.lean` | Stress test: an atomic-swap escrow through `solc_import`; its constructor, `refund`, `setPaused`, `setGuardian` and `isRefundable` against their source clauses. |
| `Examples/Stress/HashedTimelock/AnyId.lean` | `open` of a changed contract, whose swap id is an argument instead of a hash. |
| `Examples/Stress/HashedTimelock/Blockers.lean` | What stops `open`, `claim`, `getSwap` and the payment clauses, each pinned on a small program. |
| `Examples/Stress/HashedTimelock/Runs.lean` | A box theorem over `old` read on a run; `refund` settles at most one open swap, by its sender after the deadline. |
