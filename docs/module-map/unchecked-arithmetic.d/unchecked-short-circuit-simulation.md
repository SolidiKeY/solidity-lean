### Short-circuit assignment simulation

| Module | Exports |
| --- | --- |
| `Solidity/Correctness/Lowering/Sim/UncheckedShortCircuit.lean` | `UncheckedShortCircuit.statement`, `target_fuel`, `transport`, `source_small`, `simulates`: actual Source expression statements and `V07.shortAssignPrefix`, including its fresh Boolean result binder. |
| `Solidity/Examples/Lowering/Sim/UncheckedShortCircuit.lean` | Kernel controls for both operators and left outcomes, skipped writes, reached reads and aliasing; an instantiated diagram forward clause and axiom checks. |

`transport` reuses `V07.short_assignment_transport` with arbitrary context maps
and a Boolean-reflecting value relation. It retains all mapped locals and the
complete unchanged global component, and accounts for the emitted binder by
`ContextMap.wk (Thin.drop Thin.refl)`. No positional-map or distinct-index
premise is added. Both writes use actual reached-state reads.

`simulates` specializes to the existing `diagramV3.Final`: every completed
Source execution matches at `diagramV3.fuel`, completed Source runs remain
stable at larger horizons, and every completed emitted run has a matching
Source run. The actual statement completes at horizon 4; horizons 0–3 time
out before writes. The loop-free target completes even at fuel zero. Timeout
is not identified with divergence. Frames and scope checkedness are arbitrary.

This additive leaf advances `Solidity.Goals.loweringBySimulationV3` for
`ls3u-unchecked-spelling-rest`. The parent still must establish that an actual
producer emits this prefix for the associated Source statement, connect
callbacks and surrounding unchecked syntax, review entry contracts, and
compose the leaf into `RunsV3`, `FrameTotal`, `Total`, `SessionLift`, and the
original acceptance contract. No universal Production coverage, assembled
bytecode correctness, or external EVM validation follows from these controls.
