| `Examples/Stress/RewardAccumulator.lean` | Stress test: a staking contract with accumulated rewards per share; what `sol_auto` and `sol_prove` prove of its external functions, axiom pins. |
| `Examples/Stress/RewardAccumulator/Contract.lean` | The contract through `solc_import`, as written and as a port, and the importer's two refusals, each alone. |
| `Examples/Stress/RewardAccumulator/Property.lean` | Pending and paid rewards against emitted rewards, with the rounding bound, from an invariant of the storage. |
| `Examples/Stress/RewardAccumulator/Steps.lean` | Continuation rules that keep the values a run read and wrote, and the frame of each state cell. |
| `Examples/Stress/RewardAccumulator/Accrual.lean` | `updatePool` and `massUpdatePools` keep the invariant. |
| `Examples/Stress/RewardAccumulator/Stake.lean` | `deposit` and `withdraw` keep the invariant, for one more unit of rounding. |
| `Examples/Stress/RewardAccumulator/Exit.lean` | `harvest` and `emergencyWithdraw` keep the invariant. |
| `Examples/Stress/RewardAccumulator/Admin.lean` | Deployment and the owner's functions keep the invariant. |
| `Examples/Stress/RewardAccumulator/Reach.lean` | The bound after every sequence of returning calls, and a history that needs its rounding term, and one whose exits pay. |
