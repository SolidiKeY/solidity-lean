| `Examples/Stress/SlashingStaking.lean` | Stress test, a staking contract with an unbonding queue and slashing: what `sol_auto` and `sol_prove` prove of each function, and what is missing. |
| `Examples/Stress/SlashingStaking/Source.lean` | Import of the contract through solc: three of ten functions refused as written, none once the token calls are in `try` form. |
| `Examples/Stress/SlashingStaking/Books.lean` | Staked plus unbonding is the token balance less the slashed amount, over deployments and committed calls without callbacks. |
| `Examples/Stress/SlashingStaking/Blockers.lean` | The import refusals and proof failures of that contract in small, each checked. |
