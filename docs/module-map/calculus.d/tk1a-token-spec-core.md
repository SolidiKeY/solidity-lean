| `TokenSpec/Clauses.lean`, `TokenSpec/Translate.lean` | Token clause data (`token T M supply S`, `moves`, `mints`, `burns`, external tokens), what each clause says as a `FunSpec`, and the checks: `translate` succeeds exactly on accepted data (`translate_ok_iff`). |
| `TokenSpec/Conservation.lean` | Any list of storage changes that meet the own-token clauses keeps `sum(M) == S` (`Changes.keeps`). |
| `TokenSpec/Obligation.lean` | The generated obligations, the committed calls they speak of, and the SafeERC20 call an external move owes under the token line's assumptions. |
| `TokenSpec/OldKept.lean` | No statement writes a local of type `old`, so `\old` still holds the entry storage after a successful run (`Prog.old`). |
| `TokenSpec/Reads.lean` | What the compiled terms of the token clauses read: equations, sums and storage cells. |
| `TokenSpec/Fresh.lean` | The binder of `othersKept` clashes with no name it must not capture (`fresh`). |
| `TokenSpec/Terms.lean` | What the clause forms compile to and when each holds: frames, implications, and a party's term, one on entry and after the call (`party_term`). |
| `Goals/TokenSpecs.lean`, `Examples/Goals/TokenSpecs.lean` | The open goal `tokenSpecs`, and that only its part 2 (`ownTokenKept`) is unproved. |
