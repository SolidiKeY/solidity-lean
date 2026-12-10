## Self-call try composition

| Module | Exports |
| --- | --- |
| `Solidity/Correctness/Lowering/Total/Pipeline/Simulation/ExternalSelfTryCompose.lean` | `CallAgree` records local successful, caught and uncaught callee/frame outcomes. `compose` derives the whole-try relation from those outcomes, return decoding/value agreement and selected-body agreement. `compose_prefix` preserves every operand/prelude halt. `closeSuccess` and `finishSuccess` retain complete states, scope restoration and composed heap extensions. `exactPayload` is an optional byte/code bridge indexed by the existing `SelfCatch`, not a canonical decoder theorem. |
| `Solidity/Examples/Lowering/Total/Pipeline/Simulation/ExternalSelfTryCompose.lean` | Successful, caught and uncaught composition controls; complete success-state/extension control; all five payload classifications; a separating Source-error/intrinsic-catch control. |

The relation and payload bridge remain parameters. Successful callee outcomes
retain short return data, decoding failure and decoded-body execution as distinct
obligations. Caught outcomes retain Error decoder priority, both negative tests
for undecodable data, caller-state handler execution and panic-code binding via
`selfCatchResult`. Exhaustion and divergence are not identified. Prefix failures
bypass catch and restore Source outer locals with the exact failure state.

A Source callee error (`.error (.source (.revert data))`) bypasses catch; a
returned outcome (`.ok (.revert data)`) enters the Source catch. Moreover, that
plain catch is one body, whereas intrinsic self failure selects Error, Panic or
fallback bodies. Equal payload bytes alone prove neither correspondence. The
local outcome and selected-body hypotheses expose those missing bridges.
Direct intrinsic panic obtains its code from `TRun.selfPanicCode`; matching it
to Source bytes is an explicit obligation.

This independent helper contributes to `Solidity.Goals.lowerLoopsCorrect` under
H9703/H9695. Canonical goal declaration and pins remain with their existing owner.
Canonical relation/decoder specialization, actual producer and child linkage,
induction, and unsupported data-binding `catchData`/`catchBytes` forms remain
parent obligations. These exports do not claim the parent theorem or an external
EVM execution result.
