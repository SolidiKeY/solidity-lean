| `Examples/Benchmark/Governance/Ownable.lean` | OpenZeppelin owner state machine; all four function specifications proved by `sol_prove`. |
| `Examples/Benchmark/Governance/Pausable.lean` | OpenZeppelin pause state machine; all four function specifications proved by `sol_prove`. |
| `Examples/Benchmark/Governance/Voting.lean` | Direct-vote Ballot variant: one vote and tally/frame effects; all three function specifications proved by `sol_prove`. |
| `Examples/Benchmark/Governance/Timelock.lean` | Bound Ether-operation timelock: delay, cancellation and permanent completion; all four function specifications proved by `sol_prove`. |
| `Examples/Benchmark/Governance/EnglishAuction.lean` | Solidity SimpleAuction: constructor by `sol_prove`; bid, refund and final payout specifications proved by `sol_auto`. |
| `Examples/Benchmark/Governance/Multisig.lean` | Two-owner Ether multisig: constructor, revocation and threshold execution proved; fresh submission and no-double-confirmation specifications retained as unknown with snapshot/Boolean closer gaps. |
| `Examples/Benchmark/Governance/DutchAuction.lean` | Solidity by Example Dutch auction: constructor and price formula proved; `buy` (one sale, refund of the excess) retained as unknown with the nonlinear refund-leaf gap. |
| `Examples/Benchmark/Governance/Ownable2Step.lean` | OpenZeppelin two-step ownership hand-over with modifier and internal transfer; all seven specifications proved by `sol_auto`. |
| `Examples/Benchmark/Governance/AccessControl.lean` | OpenZeppelin role membership: constructor and views proved; grant, revoke and renounce retained as unknown with the two-key frame gap. |
| `Examples/Benchmark/Governance/GovernorCounting.lean` | OpenZeppelin GovernorCountingSimple: one vote per address, tally by vote type, quorum and success; all four specifications proved by `sol_auto`. |
