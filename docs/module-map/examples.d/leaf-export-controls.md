| `Examples/BenchmarkCorpus/LeafExport/WalletOk.lean` | `Swc.WalletOk.deposit_obligation` proved: the one leaf `sol_prove` leaves is exported by `sol_export` and closed by `omega` (`deposit_proved`). |
| `Examples/BenchmarkCorpus/LeafExport/WalletRefundNoSub.lean` | `Swc.WalletRefundNoSub.deposit_obligation` proved the same way (`deposit_proved`). |
| `Examples/BenchmarkCorpus/LeafExport/AccessRestriction.lean` | `SolkeyBench.AccessRestriction.disown_obligation` proved: the read after `delete owner` exported and closed (`disown_proved`). |
| `Examples/BenchmarkCorpus/LeafExport/ERC20.lean` | `Tokens.ERC20.spec_approve` proved: the guarded two-key allowance frame exported as functions `Int → Int → Int` and closed by `grind` (`approve_proved`). |
| `Examples/BenchmarkCorpus/LeafExport/RoleMint.lean` | `TokenExtensions.RoleMint.mintCore_obligation` (`_mint`) proved: the unchecked credit exported and closed by `sol_plain` (`mint_proved`). |
