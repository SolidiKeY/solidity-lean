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

## Width-preserving additive successor

The successor is `Solidity.Correctness.Lowering.Sim.diagramV4Widths` in the
same module. The original `diagramV4`, `DiagramV4.Assoc` and all original
declarations remain unchanged. New exports under
`Solidity.Correctness.Lowering.Sim.DiagramV4` are `WidthAssoc`, `AssocWidths`,
`assocWidths_iff`, `of_assocV4`, `AssocWidths.captureAligned`,
`AssocWidths.storageTyped`, `loopWidths_iff`, `initial_matchingWidths`,
`frame_matchingWidths` and `width_associated`.

The read-only checked producer dependency is published at
`be0e1756ce025e1a594a36521264943da726120c` (implementation
`4df61e5e196830d1dc98822fb036c3c5b692042f`), in
`Solidity.Correctness.Lowering.Sim.Match.CheckedOverflowV4`.
The integrated proof-sharing replacement is
`d240e790e66d37b9fb1fadddd2fa95bd3f53500a`, following the byte-identical
replacement `57754b15f432f30d4a28dbcd824c2e257978f20f`. It factors storage
and arithmetic proofs without changing the producer definitions or consumed
theorem hypotheses; its examples remain byte-identical. Consumers must retain
this exact dependency in their committed tree. The consumed declarations are
`Solidity.Correctness.Lowering.Sim.CheckedOverflowV4.produceWidths` and
`Solidity.Correctness.Lowering.Sim.CheckedOverflowV4.width_produced_body`.
The earlier `10194bba4cbced275a48921e681ce0361004b282` alignment-only
publication does not supply these exports.

`AssocWidths` is exactly the old `Assoc` or `WidthAssoc`.
The latter carries precisely the published loop-site, context and names
placement, `Aligned`, `StorageTyped`, successful `produceWidths` result and
qualified checked-producer `Reads` facts. It does not require old full-width
`Spelling`. The bridge retains the producer's original loop, `ProductionV2`,
`Accepted` and success hypotheses and returns its original-input
`SameInput` receipt. Constructor captures still use `CaptureAligned`;
the common interface gains no global `Aligned` hypothesis. Initial and
frame matching retain the full original contracts.

`Solidity.Examples.Lowering.Sim.DiagramV4.widths_narrow_control` associates
the actual accepted empty uint8-local input with arbitrary caller counter,
memo and ambient scope. `widths_old_control`, `widths_checked_control` and
`widths_constructor_control` preserve the three existing controls.
The original `narrow_caller_gap` and `diagramV4.loop_iff` remain true for
the original producer and diagram; this successor supplies an additional
branch for that accepted input, without excluding it.

Consumers must pin this successor's containing commit and obtain substantive
owner and coverage-consumer semantic review before retargeting. No consumer
is retargeted here. Width success for this control does not prove success for
all accepted inputs, either execution-simulation direction, universal
coverage or the registered goal. All remaining obligations above persist.

## Ordinary-callee additive successor

`Solidity.Correctness.Lowering.Sim.diagramV4Ordinary` changes only `Assoc`
of `diagramV4Widths`. The read-only dependency is
`Solidity.Correctness.Lowering.Sim.Match.OrdinaryCalleeV4` at
`46e2de6a79c0ce973c89ef43c50f5f7bc4274a37`; its exact `Witness` and `AssocV4`
are consumed without reconstructing the producer or modifying its hypotheses.

New exports in `Solidity.Correctness.Lowering.Sim.DiagramV4` are
`AssocOrdinary`, `assocOrdinary_iff`, `of_widths`, `of_ordinary`,
`AssocOrdinary.captureAligned`, `AssocOrdinary.storageTyped`,
`loopOrdinary_iff`, `initial_matchingOrdinary`, `frame_matchingOrdinary`
and `ordinary_associated`. Exact elimination is the entire previous
`AssocWidths` or a nonempty ordinary `Witness`. All previous checked,
unchecked, width and constructor branches inject unchanged. At loops the
association is exactly `AssocWidths`. The constructor and ordinary branches
retain their `CaptureAligned` thinning and precise renamed-slot requirements;
no global alignment premise is added. Initial and transactional-frame matching
reuse the producer's existing helpers with unchanged frame conditions.
`ordinary_associated` retains SameInput, actual ProductionV2 and Accepted.

In `Solidity.Examples.Lowering.Sim.DiagramV4`, `ordinary_control` consumes the
actual empty-function-table producer control with the original
`Solidity.Goals.elabKernelTotal` argument. `ordinary_initial` supplies matching
for every Source state of that witness. `ordinary_narrow_control` and
`ordinary_constructor_control` retain the actual original production and
acceptance receipts through the additive injection. These controls do not
prove universal coverage, runtime execution or either simulation direction.

The metadata-free and missing-unused-header-slot accepted cases remain in the
universal domain. The ordinary producer's genuine metadata refusal and its
header/context obligations are unchanged. This conditional association does
not supply the additional coverage path for those cases. The typed nonempty
slot control in the producer establishes relations, not a general production
receipt. No new premise or accepted-input exclusion repairs these gaps.

This successor must receive substantive ordinary-producer and callee-consumer
review at its published containing commit before any consumer retargeting.
No consumer is retargeted here; all original arguments and `hk` uses remain.
All previously listed universal coverage, forward/backward simulation,
CallerBound and SessionLift obligations remain open.


`DiagramV4.mixed_width_arithmetic_associated` consumes the reviewed
`CheckedOverflowV4.MixedWidthArithmeticHeadInput` structural family, derives
width-producer success internally and injects its receipt into `diagramV4Ordinary`.
It retains actual loop `ProductionV2`, `Accepted` and all `SameInput` fields.
The example `mixed_width_arithmetic_initial` additionally retains association
and initial matching for every Source state. This sufficient family allows
mixed scalar tails and repeated names; it does not prove nonempty public
elaboration, runtime execution, universal coverage or width7 representation.
