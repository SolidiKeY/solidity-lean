| Module | What it defines |
|---|---|
| `Hash/MachineV2Bridge.lean` | Version 2 of the EVM machine loop: `Evm.V2.loopRun`, one definition with no compiler override, equal to the frozen logical `Evm.loopRun` on every input (`loopRun_eq`); `Evm.V2.execFix`, code run with that loop, equal to the frozen `exec` (`execFix_eq`). No tool calls it yet. |
