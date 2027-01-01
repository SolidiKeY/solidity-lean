| `Typing/CleanTailFlow.lean` | The flow-sensitive clean-tail check `Prog.exposesNoneFlow` (`Stmt.flow`, `Prog.flow`): the storage aliases a release may have left dangling, as a set along the context (`Stale`), joined at branches, a fixpoint at loops, every caller's alias after a callee that releases; only a write through one is refused. Receiver calls, `try` and `catch` stay with `Stmt.ctSafe`. |
| `Typing/CleanTailFlow/Accepts.lean` | It accepts what `Prog.exposesNone` accepts (`Prog.exposesNoneFlow_of_exposesNone`). |
| `Typing/CleanTailFlow/Live.lean` | The invariant `FInv`: clean storage, and every alias outside the stale set live (`LiveBut`); a path whose base is not stale resolves to a live reference (`Loc.resolveT_liveBut`). |
| `Typing/CleanTailFlow/Steps.lean` | `Goes`: what an accepted flow says of a run step, for sequences, branches, loops and calls. |
| `Typing/CleanTailFlow/Leaves.lean` | The statements without a body, each against its flow. |
| `Typing/CleanTailFlow/Sound.lean` | Soundness, statement by statement (`Stmt.keeps_flow`), `Prog.run_cleanTail_flow`, and `clean_tail_flow_check`, which proves `Solidity.Goals.cleanTailFlowCheck`. |
