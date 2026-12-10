| `Correctness/Lowering/Total/Pipeline/Allocation/ElabIntervals/StmtControl.lean`, `Examples/Lowering/Total/Pipeline/Allocation/ElabIntervals/StmtControl.lean` | Independent floors for the actual statement-control arms, downstream of the immutable `ElabIntervals.Above` framework. |

## Statement-control exports and obligations

Namespace: `Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtControl`.
Every export concludes `Above n (elabStmt1With C rc <arm>)` for unrestricted
records, contracts, floors and arm arguments, under `FreshNames`.

| Exports | Universal callback premises at floor `n` |
| --- | --- |
| `ret_above`, `brk_above`, `cont_above`, `hole_above` | None; out-of-place refusal arms. |
| `whileLoop_above`, `forLoop_above`, `doWhile_above` | `∀ ss, Above n (rc.elabStmtsP ss)`; `lowerLoops` uses the existing `lowerLoops_keeps` law. |
| `loop_above` | `∀ Γ p e w, Above n (rc.loopExpr Γ p e w)`; `∀ Γ q, Above n (rc.loopQ Γ q)`; `∀ Γ ss, Above n (rc.elabScope Γ ss)`. |
| `block_above`, `unchecked_above`, `checked_above` | `∀ ss, Above n (rc.elabBranch ss)`. |
| `ite_above` | `∀ Γ ss, Above n (rc.elabScope Γ ss)`. |
| `require_above`, `assert_above`, `revert_above`, `assumeFalse_above`, `eval_above` | None; checker, reader and context floors derive from existing laws. |

These premises are local induction obligations for the original lane, not
new `Request` restrictions or a premise about the complete statement run.
No alternate callback record is introduced. List/option traversal floors
compose the existing bind/pure laws. The unrestricted loop annotation covers
quantified-only normalization, auto/unwind, plain and quantified invariants,
scalar and lexicographic variants, and every malformed-annotation refusal.
Checked blocks cover outermost mode, matching nesting, incompatible nesting,
and both frame/failure-data flags. Assertion covers both failure selections.

Joint validation requires immutable checkpoint
`63de95c529d816c2382fd896b265d562fc6da510` or its applicable landed successor.
The input is neither edited nor submitted by this lane. Imports point from
StmtControl to ElabIntervals, never back into it. Whole-statement and whole-run
assembly, allocation obligations (a)–(d), tuple/declaration/assignment/call/try
and other revert arms remain with the original lane. The separate registered
`lowerLoopsCorrect` target is not replaced by these counter-floor statements.

The controls execute total arms with allocating stand-in callbacks and check
successful counters and distinct refusals. They do not execute the partial
recursive knot or establish external EVM behavior.

The API controls apply every floor export to the allocating callback record,
discharging its local callback obligations from `keeps_freshCapture` and the
public bind/pure laws. No complete-statement or uninvoked-callback floor is
supplied. Executable `#guard` surface-loop and conditional controls check
successful final counters of 8 or 9 from an initial floor of 7; these concrete
execution checks are distinct from the universal kernel floor proofs.
