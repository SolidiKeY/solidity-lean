| `Correctness/Lowering/Sim/Match/CalleeResidualV4.lean` | Exact consumer residual receipts, metadata-free ordinary witness refusal and unused-header Source-context obstruction; no new association branch. |
| `Examples/Lowering/Sim/CalleeResidualV4.lean` | Definitional identity with the existing constructor reconciliation fixtures and reuse of its constructed witness through DiagramV4; no universal coverage claim. |

### Residual contract proposed for owner review

The accepted-input obligation stays unchanged: for every original callee body
`b` and emitted result `u`, actual `ProductionV2 productionNames b u` and
`Accepted u` must yield a body `b'` with `b'.SameInput b`, the same production
and acceptance receipts, and a context map carrying the chosen association.
SameInput preserves site, raw input, return slots, scope and pre-state. It may
replace the resolved Source program, but cannot fabricate metadata, a header,
a caller slot, a different request or a different result.

The published additive contract remains `DiagramV4.AssocOrdinary`: every
`AssocWidths` branch or the existing ordinary association. This packet proposes
no replacement for that definition and no new semantic interface. Any later
residual branch must retain all existing branches, `CaptureAligned`, storage
typing, exact renamed slots and the frozen forward/backward simulation and
transactional-frame obligations. Producer success alone does not establish
`Reads`, a context map, alignment or execution simulation.

| Exact consumer fixture (`CoverageV3.Callee`) | Actual production and result | Applicable existing exports | Remaining boundary |
| --- | --- | --- | --- |
| `metadataFreeBody`, declaration `metadataFreeDeclaration` | `metadataFree_production hk`, accepted `constructorEmitted`, empty target context and names | `OrdinaryCalleeV4.produce_missing_metadata` applies for every reconstruction site | Source reconstruction refuses `sourceDecl = none`. Proposed `metadataFree_no_witness` rules out an ordinary witness even after SameInput rebinding. It does not assert that every other diagram branch is impossible. |
| `unusedParameterBody`, declaration `unusedParameterDeclaration` | `unusedParameter_production hk`, same accepted `constructorEmitted`; retained unused Boolean parameter, no caller locals | `produce_function` and `produce_body_frame` expose the exact header and body context on successful ordinary reconstruction | Proposed `unusedParameter_nonempty` and `unusedParameter_no_binding_map` retain the nonempty Source/empty target obstruction; `unusedParameter_no_witness` connects it to the exact same-input ordinary witness through the existing `Session.Reads.before` export. Success is a hypothesis in these exports, not an executed success receipt. No projection erasing the Source header or invented target slot is authorized. |
| `constructorBody`, declaration `constructorDeclaration` | `constructor_production hk`; the existing constructor example additionally proves unconditional actual production | Existing example `constructor_witness` and `DiagramV4.constructor_associated` | Proposed example `constructor_correspondence` reuses the already constructed witness after definitional fixture identity checks. This closes only this concrete constructor association, not arbitrary constructor reconstruction or simulation. |

`residual_receipts` preserves the consumer's `elabKernelTotal` premise rather
than presenting an assumed producer success as execution. The constructor
example's unconditional receipt is separately identified. No metadata-free or
missing-header association is supplied. The missing header is specifically a
missing target slot for the retained source parameter, not missing metadata.

The proposed exports above form an obstruction and correspondence packet for
the ordinary producer, DiagramV4 owner and callee consumer. Their substantive
review must precede any new interface freeze, implementation or adoption.
Constructor reconciliation code is reused directly; historical review evidence
that cannot be retrieved is UNVERIFIABLE, not a new proof prerequisite.
Shared integration remains with DiagramV4; universal same-input coverage and
final consumption remain with the callee consumer. This bounded packet does
not discharge `Solidity.Goals.loweringBySimulationV3`.
