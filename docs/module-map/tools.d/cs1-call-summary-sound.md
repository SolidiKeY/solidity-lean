| `Goals/CallSummarySoundV2.lean` | Intrinsic call outcomes, actual callee execution witnesses, ensures and exact returned environments; cached evidence is extracted from the observed check result. |
| `Automation/Summary/Run.lean` | Call/callee run correspondence, including original halt, global-frame and local-frame guarantees. |
| `Automation/Summary/Sound.lean` | `call_summary_sound` connects direct and returned certificates to `callSummarySound_v2`, without a separately supplied cached certificate. |
