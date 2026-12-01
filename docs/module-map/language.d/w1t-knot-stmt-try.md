| `Correctness/Elab/StmtClosureTry.lean` | Callback agreement for the closed statement arm and the checks generated ahead of a try success block. |
| `Examples/ElabTotal/StmtClosureTry.lean` | Closed require, signed try and decode height checks. |

The Stmt stability proof can apply `elabStmt1ClosedWith_agree_of_sites` to an outer arm and its direct rewrite. `elabStmt1With_tryCall_agree_decodePrefix` restricts the success callback to production range and enum checks followed by the original body. `tryDecodeCheck_height` bounds one such check. The concrete knot rank must still decrease at each reached callback.
