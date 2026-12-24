| `Examples/Stress/CdpVault.lean` | Stress test, a collateralized debt vault under an oracle price: after `mint` or `withdraw` every open position meets the ratio if the others met it at the new price; false without that. |
| `Examples/Stress/CdpVault/Contract.lean` | Import of the contract through solc: five of fifteen functions refused as written, none once the oracle calls are in `try` form. |
| `Examples/Stress/CdpVault/Specs.lean` | What `sol_auto` and `sol_prove` prove of each function but `liquidate`. |
| `Examples/Stress/CdpVault/Liquidate.lean` | Two clauses of `liquidate`, by `sol_prove`. |
| `Examples/Stress/CdpVault/Run.lean` | Rules for committed runs that keep the computed values; what the price fetch and the ratio check of the vault do. |
| `Examples/Stress/CdpVault/Blockers.lean` | The import refusals and proof failures of that contract in small, each checked. |
