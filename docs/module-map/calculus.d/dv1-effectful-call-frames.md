| `Calculus/CallFrames/{LocSet,Frame,Agree}.lean` | Typed location sets of `assignable` and `reads`, their comparison, and storages that agree outside one. |
| `Calculus/CallFrames/{Check,Locals,Stmts,Sound}.lean` | The checks `assigns` and `reads` of a callee, and that a run of a callee checked by `assigns` that returns no memory leaves every location outside its set as it was. |
| `Calculus/CallFrames/{ReadsStmts,Reads,Parting}.lean` | A callee checked by `reads` that returns no memory runs the same after writes apart from its set, and the formulas two locations part under. |
| `Calculus/CallFrames/{Contract,Keep}.lean` | A call by its callee's contract and frame, and the caller's facts it keeps. |
| `Calculus/CallFrames/{Notation,Main}.lean` | `locs![…]`, `core_contract_frame`, and the proof of the goal `effectfulCallFrames`. |
