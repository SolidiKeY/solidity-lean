# Additive lowering diagram V4

Target: `Solidity.Goals.loweringBySimulationV3`, unchanged in
`Solidity/Goals/LoweringDiagramV3.lean`.

| Module | Interface |
| --- | --- |
| `Correctness/Lowering/Sim/Match/DiagramV4.lean` | `Solidity.Correctness.Lowering.Sim.diagramV4`; `Assoc`, `assoc_iff`, `of_assocV3`, `of_checked`, `of_constructor`, `Assoc.captureAligned`, `Assoc.storageTyped`, `loop_iff`, `initial_matching`, `frame_matching`, `checked_associated`, `constructor_associated` in namespace `Solidity.Correctness.Lowering.Sim.DiagramV4` (except `diagramV4`) |
| `Examples/Lowering/Sim/DiagramV4.lean` | Old, checked-loop and constructor production controls; exact site identities for loop `1a8107d954d39b5b24579564671bf3ff51b3f636` and constructor `579bd4adf3adb933283f91637ce81a192e7f2c16` |

The immutable declaration identity is the fully qualified name paired with the
Git commit containing this module. Consumers must pin that commit when reviewing
or retargeting. The two imported producer modules are read-only:
`Solidity.Correctness.Lowering.Sim.Match.CheckedOverflowV4` and
`Solidity.Correctness.Lowering.Sim.Match.ConstructorV4` (their public namespaces
omit `Match`).

Only `Assoc` changes from `diagramV3`. Fuel, value/global relations and the
transactional `FrameRel` definition remain V3's. The exact constructor witness
retains `CaptureAligned`, renamed slots, actual production and storage typing.
The constructor lift retains the supplied `SameInput` proof for the original
input. Filling target-only captures proves matching, not execution agreement
for arbitrary capture values. There is no global alignment hypothesis. Frames still require `static = false`
and `checked = true`. `ProductionV2`, `Accepted` and `SameInput` are unchanged.

## Handoff boundary

This interface establishes association and total initial/frame matching, not
execution simulation or universal coverage. Remaining obligations include both
forward and backward `SimulatesV2`, universal accepted-input `TotalV2` (including
all loop/callee/recursive arguments and existing `hk` uses), `CallerBound`, and
`SessionLift`. Producer success is conditional: the checked producer still needs
canonical decoding and inference success; constructors need the exact resolver
binding witness. The parent tasks retain their accepted-input proofs, reviews
and full validation. `ls3b-coverage-v3` waits on both parents and this diagram.

Owner and coverage-consumer semantic review are required before any consumer is
retargeted. No consumer is retargeted here; frozen V3 remains unchanged. This
module does not authorize assuming the registered goal, producer success,
simulation, or coverage. Historical site evidence not available locally is
UNVERIFIABLE and does not replace current kernel checks.

The existing `Solidity.Examples.Lowering.Sim.CheckedOverflowV4.narrow_caller_gap`
retains `ProductionV2` and `Accepted` while the fixed checked producer returns
`none` for an 8-bit uint local. Parent and coverage-consumer work must retain
this accepted-input case in the universal domain and discharge its association
obligation. No missing export is needed for the bounded composition above.
