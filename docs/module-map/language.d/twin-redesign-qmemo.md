| Module | What it defines |
|---|---|
| `Correctness/IntrinsicSession/Storage/RunV2Bridge.lean` | Version 2 of the typed loop: `TLoop.V2.run` is one least-fixed-point definition with no compiler override, equal to the frozen logical `TLoop.run` on every input (`run_eq`); finite-turn observations with their limit correspondence. No consumer is migrated. |
| `Hash/MachineV2Bridge.lean` | Version 2 of the EVM machine loop: `Evm.V2.loopRun`, one definition with no compiler override, equal to the frozen logical `Evm.loopRun` on every input (`loopRun_eq`); suspended small-step observation of machine code. No consumer is migrated. |
