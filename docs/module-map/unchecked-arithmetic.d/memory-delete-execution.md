# Intrinsic memory deletion execution

Solidity/Correctness/Lowering/Total/Pipeline/Simulation/MemoryDeleteExecution.lean (deleted; no longer checked)
is an independent target execution helper for `Solidity.Goals.loweringBySimulationV3`.
It fills the `deleteMem` gap explicitly left by `StraightPushTuple`.
It proves no Source equivalence, decoder specialization, accepted-domain coverage,
child correspondence, or final simulation composition.

| Exports | Intended use |
| --- | --- |
| `deleteMem_var` | Default allocation and local rebinding, including an unset local; returns the allocation's exact `Out.ext`. |
| `deleteMem_loc`, `addr_index`, `addr_field` | Expose address evaluation before clearing; receiver before index. Nested receivers retain their own read failures. |
| `clearT_prim`, `clearT_ref` | Complete primitive write and reference allocation/write equations. Reference addresses are weakened across allocation; full returned states and the allocation witness are retained. |
| `deleteMem_addr_ok`, `deleteMem_addr_error` | Compose a child address result without assuming a complete execution correspondence. |
| `deleteMem_prim_ok`, `deleteMem_prim_write_error` | Primitive heap-write success or bounds failure after successful address evaluation. |
| `deleteMem_ref_ok`, `deleteMem_ref_write_error` | Reference heap-write success or bounds failure on the grown heap. Failure returns only the halt, as the existing executor specifies. |
| `field_write_ne_none`, `ref_field_write_ne_none` | Rule out impossible field-write failure premises, including after allocation. |
| `clearT_revertOnly`, `deleteMem_ends` | Failures can only revert; exhaustion and divergence are separately impossible. |
| `deleteMem_var_lift`, `deleteMem_loc_lift` | Compose with existing allocation and address/clearing weakening laws under local-context extension. |
| `stmt_run`, `stmt_runF` | Connect the actual `.deleteMem` statement (with its unchanged default-validity proof) and every fuel value, including zero, to the atom. |

Allocation remains `State.allocDefaultG`, using the existing total default copier.
No capacity check or new fuel convention is introduced. Use the existing
`State.allocDefaultG_lift`, `clearT_lift`, and `TRun.deleteMem_wk` laws from
`Semantics/RunWk.lean` to transport these equations across local-context extension;
`MAddr.wk` handles heap growth inside the reference clearing equation. The
composing assignments must establish address correspondence, then compose this
atom with `StraightExecution.captured_run` to retain capture/drop and heap witnesses.
The elaborator's `Arms.lean` delete arm selects this atom only after `defaultOkS`;
value-local deletion instead lowers to `assignLocal` and is outside this helper.

Solidity/Examples/Lowering/Total/Pipeline/Simulation/MemoryDeleteExecution.lean (deleted; no longer checked)
contains kernel-checked primitive, variable and reference-default controls. They
observe the complete heaps, local identities, preservation of old objects, fresh
empty objects and exact extension witnesses. Failure controls exercise unset and
nested receivers, index-expression reads, primitive bounds and reference bounds.
The generic field lemmas rule out field-write failure; `no_exhaustion` and
`no_divergence` rule out those proposed controls independently. Axiom inspections
cover every exported helper and control. These controls are intrinsic-model
proofs, not external solc/EVM tests or universal Source coverage.
