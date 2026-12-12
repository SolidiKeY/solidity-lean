| Module | What it defines |
|---|---|
| `Correctness/IntrinsicSession/Storage/RunV2Bridge.lean` | Version 2 of the typed loop: `TLoop.V2.run` is one least-fixed-point definition with no compiler override, equal to the frozen logical `TLoop.run` on every input (`run_eq`); `Prog.runCV2`, the compiled typed run with that loop, equal to `Prog.runR` (`Prog.runCV2_eq_runR`); finite-turn observations with their limit correspondence. No tool calls it yet. |
| `Hash/MachineV2Bridge.lean` | Version 2 of the EVM machine loop: `Evm.V2.loopRun`, one definition with no compiler override, equal to the frozen logical `Evm.loopRun` on every input (`loopRun_eq`); `Evm.V2.execFix`, code run with that loop, equal to the frozen `exec` (`execFix_eq`). No tool calls it yet. |
