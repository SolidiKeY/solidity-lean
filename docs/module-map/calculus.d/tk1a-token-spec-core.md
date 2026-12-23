| `TokenSpec/Clauses.lean`, `TokenSpec/Translate.lean` | Token clause data (`token T M supply S`, `moves`, `mints`, `burns`, external tokens), what each clause says as a `FunSpec`, and the checks: `translate` succeeds exactly on accepted data (`translate_ok_iff`). |
| `TokenSpec/Conservation.lean` | Any list of storage changes that meet the own-token clauses keeps `sum(M) == S` (`Changes.keeps`). |
| `TokenSpec/Obligation.lean` | The generated obligations, the committed calls they speak of, and the SafeERC20 call an external move owes under the token line's assumptions. |
| `Goals/TokenSpecs.lean`, `Examples/Goals/TokenSpecs.lean` | The open goal `tokenSpecs`, and that only its part 2 (`ownTokenKept`) is unproved. |
