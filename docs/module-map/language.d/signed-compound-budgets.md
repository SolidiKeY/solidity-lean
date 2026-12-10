| `Correctness/Elab/KnotStable/SignedCompoundBudgets.lean` | Rank-independent assignment/compound reserve algebra; consumes the full signed addW/subW output bound, including both binary credits, and retains actual `Stmt1Site.opAssignP` context, output identity and branch guards. |
| `Examples/ElabTotal/SignedCompoundBudgets.lean` | Unequal binary credits, nonzero operand potentials, and successful negative-literal operator exchange at selected call-output sites. |

The parent supplies the output-bound hypothesis from the retained
`narrowWrapNode_addW_potential` and `narrowWrapNode_subW_potential` exports,
and compatible concrete reserves. This module does not establish a unified
rank, other selected-site/root decreases, composition, captured-output/memo/reader
invariants, stability, consumers, or unconditional kernel acceptance. The
parent rescue history, saved498 prerequisite-first integration, queued signed-wrap
checkpoint and all remaining global obligations are unchanged.
