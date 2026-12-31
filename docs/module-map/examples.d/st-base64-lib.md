| `Examples/Stress/Base64Lib.lean` | Stress test on a Base64 codec: the specifications refused and the goals the closers leave open, each pinned beside a neighbouring goal that is proved. |
| `Examples/Stress/Base64Lib/Import.lean` | The contract through the solc JSON import: all ten rows elaborate; public getters have no row. |
| `Examples/Stress/Base64Lib/Specs.lean` | Constructor, owner functions with frames and `encodedLength` from their NatSpec, with their reverts and successes; `sextet` clause by clause. |
| `Examples/Stress/Base64Lib/Codec.lean` | `encode`/`decode` on the RFC 4648 vectors, three texts `decode` rejects, one non-canonical text it accepts, and `textOf`. |
| `Examples/Stress/Base64Lib/Publish.lean` | `publish`: reverts on zero-filled inputs of any length, effect and success for one byte from any state, one run with the stored text. |
