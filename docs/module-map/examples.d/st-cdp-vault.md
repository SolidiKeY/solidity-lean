| `Examples/Stress/CdpVault.lean` | Stress test, a collateralized debt vault under an oracle price, in `try` form: after a committed `mint` or `withdraw` every open position meets the ratio at the stored price if the others met it at that price; false without that. |
| `Examples/Stress/CdpVault/Contract.lean` | Import of the contract through solc: five of fifteen functions refused as written, none once the oracle calls are in `try` form. |
| `Examples/Stress/CdpVault/Specs.lean` | What `sol_auto` and `sol_prove` prove of the external functions but `liquidate`, and what is missing. |
| `Examples/Stress/CdpVault/Liquidate.lean` | Two clauses of `liquidate`, by `sol_prove`. |
| `Examples/Stress/CdpVault/Run.lean` | What the price fetch and the ratio check of the vault do on committed runs, and the frames of its positions. |
| `Examples/Stress/CdpVault/Blockers.lean` | Import refusals and proof failures of that contract in small, each checked. |
