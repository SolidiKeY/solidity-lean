| `Examples/Benchmark/LeafExport/WalletOk.lean` | `Swc.WalletOk.deposit_obligation` proved: the one leaf `sol_prove` leaves is exported by `sol_export` and closed by `omega` (`deposit_proved`). |
| `Examples/Benchmark/LeafExport/WalletRefundNoSub.lean` | `Swc.WalletRefundNoSub.deposit_obligation` proved the same way (`deposit_proved`). |
| `Examples/Benchmark/LeafExport/AccessRestriction.lean` | `SolkeyBench.AccessRestriction.disown_obligation` proved: the read after `delete owner` exported and closed (`disown_proved`). |
| `Examples/Benchmark/LeafExport/ERC20.lean` | `Tokens.ERC20.spec_approve` proved: the guarded two-key allowance frame exported as functions `Int → Int → Int` and closed by `grind` (`approve_proved`). |
| `Examples/Benchmark/LeafExport/RoleMint.lean` | `TokenExtensions.RoleMint.mintCore_obligation` (`_mint`) proved: the unchecked credit exported and closed by `sol_plain` (`mint_proved`). |
| `Examples/Benchmark/LeafExport/FeeSplit.lean` | `FixedPoint.FeeSplit.pendingPayment_obligation` proved: the pro-rata bound exported and closed by `sol_div_plain` (`pendingPayment_proved`). |
| `Examples/Benchmark/LeafExport/OZNonces.lean` | `SolkeyOz.OZNonces.useCheckedNonce_obligation` proved: the wrapping add under the Boolean `!=` binding exported and closed (`useCheckedNonce_proved`). |
| `Examples/Benchmark/LeafExport/WadMath.lean` | `FixedPoint.WadMath`'s `mulDivDown`, `mulDivUp`, `wDivDown`, `wDivUp` proved: the quotient-of-product leaves exported and closed by `sol_div_plain` (`*_proved`). |
