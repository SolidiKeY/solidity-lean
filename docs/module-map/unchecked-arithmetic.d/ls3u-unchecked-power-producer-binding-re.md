# Unchecked power producer binding

| Module | Purpose |
|---|---|
| `Correctness/Lowering/Sim/Match/UncheckedV2/ProducerPower/Readback.lean` | Checked signed readback after an explicit word capture, including parsed-name aliases. |
| `Correctness/Lowering/Sim/Match/UncheckedV2/ProducerPower/UnsignedWriteback.lean` | Unsigned power assignment fit checking and emission after actual preprocessing. |
| `Examples/Lowering/Sim/UncheckedV2/ProducerPower/UnsignedEntry.lean` | Actual transparent unsigned-entry execution: wrapping, aliases, collisions and exact fit errors. |
