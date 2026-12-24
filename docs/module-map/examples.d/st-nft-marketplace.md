| `Examples/Stress/NftMarketplace.lean` | Stress test: an NFT marketplace with listings, escrowed offers, a fee and pull payments; what is proved and what is not. |
| `Examples/Stress/NftMarketplace/Contract.lean` | The contract through the solc importer: one function of 14 refused, none once its token call is in `try` form. |
| `Examples/Stress/NftMarketplace/Clauses.lean` | `clauses_theorem`: a specification proved a few clauses at a time; `unbooked`, a payable entry without its booking. |
| `Examples/Stress/NftMarketplace/Specs.lean` | Eleven functions proved against their whole specification. |
| `Examples/Stress/NftMarketplace/Sales.lean` | `buy` in part and one clause of `acceptOffer`. |
| `Examples/Stress/NftMarketplace/Blockers.lean` | What stops the automation, each on a small program beside what holds. |
| `Examples/Stress/NftMarketplace/Rules.lean` | Steps of a run with callbacks, for any contract: guards, `try` calls, payments, calls with results, structs in memory, `delete`. |
| `Examples/Stress/NftMarketplace/Books.lean` | `Books`: the balance covers all pending withdrawals and escrowed offers; what each kind of write does to it. |
| `Examples/Stress/NftMarketplace/Functions.lean` | Every function keeps the books, with callbacks. |
| `Examples/Stress/NftMarketplace/Solvency.lean` | Solvency of every world reached from a deployment, when re-entering code hands back the books in order; a reached world that holds an offer. |
