| `MachineSpec/ObligationRun/Place.lean` | The block `SProg.chain` places in a context without snapshots, placed past `old` and `oldNet`: the two runs agree and the snapshots keep their values (`Past.chain_run`). |
| `MachineSpec/ObligationRun/Pieces.lean` | What the pieces of `specObligation` are (`shape`) and which of them `MachineSpec.entry` reads (`entry_pieces`): the same parameters, facts, requires and call, the invariants only in the obligation. |
| `MachineSpec/ObligationRun/Ledger.lean` | Two ledgers with the same entries (`SameNet`); no expression reads the ledger, and assignments, array operations and payments read it through its entries only (`ByEntry`). |
| `MachineSpec/ObligationRun/Land.lean` | The update of an obligation lands on the entered state, with the storage and the ledger before the payment in its snapshots (`resolve_lands`). |
| `MachineSpec/ObligationRun/Blind.lean` | What two states share (`Sees`) and the terms that denote the same in both (`Blind`), symbol by symbol. |
| `MachineSpec/ObligationRun/Fit.lean` | What a clause names (`Fit`), and that its parts name no more. |
| `MachineSpec/ObligationRun/Compile.lean` | A clause's terms read no more than the clause names (`term_blind`). |
| `MachineSpec/ObligationRun/Clause.lean` | An invariant as the obligation compiles it is `Sat` in the world its state commits to, if it is `Persistent` (`sat_iff`), and keeps when time passes (`Sat.atTime`). |
| `MachineSpec/ObligationRun/LedgerRun.lean` | From ledgers with the same entries a program halts alike or ends alike (`run_sameNet`). |
| `MachineSpec/ObligationRun.lean` | A proved obligation at a run of the function: invariants and ensures clauses after a call (`Proved.call`) and after a deployment (`Proved.deploy`), and the names an ensures clause knows (`postContext_names`). |
