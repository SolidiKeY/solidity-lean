| `Examples/Stress/Base64Lib.lean` | Stress test on a Base64 codec: the specifications refused and the goals the closers leave open, each pinned beside a neighbouring goal that is proved. |
| `Examples/Stress/Base64Lib/Import.lean` | The contract through the solc JSON import: all ten rows elaborate; public getters have no row. |
| `Examples/Stress/Base64Lib/Specs.lean` | Constructor, owner functions with frames, `encodedLength` and `sextet`: what they change, keep, and when they revert. |
| `Examples/Stress/Base64Lib/Codec.lean` | `encode`/`decode` on the RFC 4648 vectors, reverts of `decode`, `textOf` and `publish`, and `publish` of one byte from any state. |
| `Examples/Stress/Base64Lib/Reference.lean` | Base64 on lists: length and round trip for every byte list (not about the contract). |
