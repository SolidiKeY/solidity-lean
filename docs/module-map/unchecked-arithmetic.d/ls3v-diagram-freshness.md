| Module | Purpose |
| --- | --- |
| `Correctness/Lowering/Sim/Match/DiagramV4/Freshness.lean` | `Solidity.Correctness.Lowering.Sim.DiagramV4.lower_fresh_of_lowered` derives the unchanged `LowerFresh` from `Lowered` for every `FreshNames`, body and emitted output. `lower_fresh_of_production`, `lower_fresh_of_productionV2` expose receipt corollaries. |
| `Examples/Lowering/Sim/DiagramV4/Freshness.lean` | `loop_control`, `nonempty_loop_control`, `loop_snapshot_control`, `callee_control`, `recursive_lowered`, `recursive_control`, `arbitrary_names_control` and `ordinary_receipt_control` apply the universal theorem to actual successful lowering and arbitrary recursive metadata. |

The site split extracts the actual lowering equation. Loops reuse
`Total.Pipeline.Allocation.LoopCounter.lowerLoops_preserves`; both callee
constructors reuse `ConstructorModifierCounter.callee_preserves`. No preservation
proof is duplicated. The conclusion retains counter monotonicity and exactly
the frozen loop-local/memo clause, with no association, acceptance, decoding,
producer-success, fresh-state or site-exclusion premise.

`Diagram.SimulatesV2` requires `LowerFresh b u` immediately after its production,
acceptance and association premises. `lower_fresh_of_production production`
discharges precisely this conjunct for `diagramV4Ordinary` (and any other
diagram); the other simulation conjuncts remain obligations. No consumer is
retargeted and no shared association interface is adopted here.

This increment supplies freshness only. Both-sign public Receipt/Source/frozen/
session linkage; caller/seed/admission/modes/recursive/arithmetic obligations;
constructor A393/B353/C226 integration; universal coverage and refusal
elimination; nonempty semantics; full forward/backward simulation, fidelity,
fuel and stability; CallerBound, SessionLift and B1 repair remain open.
Existing accepted inputs, premises, exclusions, budgets and counterexamples
are unchanged. Kept diagram 98c863668e22 and rescue ca6199154332 provenance
remain relevant; missing historical evidence is UNVERIFIABLE and nonblocking.
