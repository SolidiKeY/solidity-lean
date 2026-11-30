| `Source/ExecutionObservation.lean` | Lossless complete Source results and horizon families; finite timeout and unresolved-family distinction. |
| `Semantics/ExecutionObservation.lean` | Lossless intrinsic results, preserving exhaustion separately from divergence. |
| `Correctness/Lowering/Total/ExecutionObservation.lean` | Actual-execution exports; `Matches`, `SimulatesAt`, `simulatesAt_iff` and `contractV2_iff_observed` transport the complete frozen V2 obligations without discharging them. |
| `Examples/Lowering/Total/ExecutionObservation.lean` | Empty-program timeout/success, revert payload fidelity and actual intrinsic exhaustion. |
