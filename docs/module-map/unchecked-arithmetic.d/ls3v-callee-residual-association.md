| `Correctness/Lowering/Sim/Match/CalleeResidualV4.lean` | Exact callee receipts, metadata-free ordinary witness refusal and retained-header context obstruction; no new association branch. |
| `Examples/Lowering/Sim/CalleeResidualV4.lean` | Constructor fixture identities and existing witness reuse through DiagramV4; no universal coverage claim. |

### Residual contract and exported boundaries

The unchanged obligation quantifies over every original callee body `b` and
result `u`: actual `ProductionV2 productionNames b u` and `Accepted u` must yield
`b'` with `b'.SameInput b`, the same receipts and a map carrying the association.
SameInput preserves site, raw input, return slots, scope and pre-state. Replacing
resolved Source cannot fabricate metadata, a header, caller slot, request or result.

`DiagramV4.AssocOrdinary` remains additive: `AssocWidths` or the existing ordinary
association. This packet adds no interface. Any later branch must preserve those
branches, `CaptureAligned`, storage typing, exact renamed slots and frozen
forward/backward simulation and transactional-frame obligations. Producer success
alone supplies neither `Reads`, a map, alignment nor execution simulation.

The following are exact `CoverageV3.Callee` fixtures, all producing the accepted
`constructorEmitted` with empty target context and names:

| Fixture | Existing producer export and remaining obligation |
| --- | --- |
| `metadataFreeBody` / `metadataFreeDeclaration` | `produce_missing_metadata` refuses `sourceDecl = none` at every site. `metadataFree_refused` and `metadataFree_no_witness` preserve this refusal even after SameInput rebinding. They exclude the existing ordinary Witness, not every diagram branch. |
| `unusedParameterBody` / `unusedParameterDeclaration` | Conditional `produce_function` and `produce_body_frame` retain the unused Boolean parameter. `unusedParameter_nonempty` and `unusedParameter_no_binding_map` expose the singleton Source/empty target obstruction; `unusedParameter_no_witness` uses `Session.Reads.before` to bind it to the exact ordinary Witness. No executed reconstruction success is claimed. Header erasure or an invented target slot is not authorized. |
| `constructorBody` / `constructorDeclaration` | Definitional identity controls allow reuse of the constructed `constructor_witness` through `DiagramV4.constructor_associated`. `constructor_correspondence` proves this concrete association only, not arbitrary constructor reconstruction or simulation. |

`residual_receipts` reuses each fixture's actual lowering receipt under the original
`elabKernelTotal` premise. The existing constructor example separately supplies
unconditional production (`constructor_receipt`). No metadata-free or missing-header
association is supplied; here the missing header means a missing target slot for
the retained Source parameter, not missing metadata.

This obstruction/correspondence packet requires substantive ordinary-producer,
DiagramV4-owner and callee-consumer review before any new interface freeze, implementation or
adoption. Constructor reconciliation is reused; unavailable historical evidence
is UNVERIFIABLE, not a proof prerequisite. Shared integration stays with DiagramV4;
universal same-input coverage and final consumption stay with the callee consumer.
This checkpoint does not discharge `Solidity.Goals.loweringBySimulationV3`.
