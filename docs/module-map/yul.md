<!-- Generated from docs/module-map/yul.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# yul module index

Canonical descriptions and source links are in the linked fragments.

| Modules | Canonical fragment | Sources |
|---|---|---|
| `Yul.lean`, `Yul/Words.lean`, `Yul/Builtins.lean`, `Yul/Syntax.lean`, `Yul/ExpressionCheck.lean` | [00-base.md](yul.d/00-base.md) | [VY1](../feature-work/inline-assembly-vy1.md) [VY2](../feature-work/yul-physical-memory.md) [VY3](../feature-work/inline-assembly-vy3.md) [VY4](../feature-work/inline-assembly-vy4.md) [lane](../feature-work/inline-assembly-vy3.md) |
| `Yul/BlockTyping.lean`, `Yul/ClosedRun.lean`, `Yul/OpenComposition.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/WordLogic.lean`, `Yul/WordRules.lean`, `Yul/WordAdapterLogic.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/RawSource.lean`, `Yul/RawSourceAdapter.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Checks/**`, `Frontend/SolcJson/Yul*.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryLoopHorizon.lean`, `Evm/MemoryLoopFiniteHorizon.lean` (+`Controls`) | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryRecursiveDemandViews.lean`, `Evm/MemoryRecursiveDemandBounds.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryRecursiveOneTurn.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryRecursiveCert.lean`, `Evm/MemoryRecursiveCompile.lean`, `Evm/MemoryRecursiveSound.lean`, `Evm/MemoryRecursiveDispatch.lean`, `Evm/MemoryMixedLoop.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/**` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Adapters/P6ByteWriteOrder{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Adapters/MemoryBytes{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Adapters/RawPhysical{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/ComputedPlacement{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/ComputedAllocation{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/ComputedAllocationWrite{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/MemoryImageOrder{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/MixedHeapOrder{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/InventoryDecodeOrder{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/InventoryCandidateOrder{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/InventoryReplay{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/SnapshotHashBinding{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/CalldataHashBinding{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Adapters/ComputedFrameHeap{,Controls}` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Adapters/**` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/**` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/PureStatements.lean`, `Yul/Compilation/ScopedStatements.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/OpenExpressions.lean`, `Yul/Compilation/OpenStatements.lean`, `Yul/Compilation/ScopedRawStatements.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/NormalControl.lean`, `Yul/Compilation/NormalStackTransport.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/PhysicalStore.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/**` | [00-base.md](yul.d/00-base.md) |  |
| `Lowering/P8/FailureProjection.lean`, `Lowering/P8/SourceRealization.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Composition/**` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/SelfDestructBuiltinControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/{,Checks/}LocalBool*` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/**` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/LoopClassification.lean`, `Bridge/SolidityBridge/Yul/LoopSelection.lean`, `Bridge/SolidityBridge/Yul/LoopSelectionControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/JsonCompilation.lean`, `Bridge/SolidityBridge/Yul/JsonCompilationControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ScopedControl.lean`, `Bridge/SolidityBridge/Yul/ScopedControlControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/RecursiveScopes.lean`, `Bridge/SolidityBridge/Yul/RecursiveScopesControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/StructuredJson.lean`, `Bridge/SolidityBridge/Yul/StructuredJsonControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/SwitchCompilation.lean`, `Bridge/SolidityBridge/Yul/SwitchCompilationControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/SwitchControl.lean`, `Bridge/SolidityBridge/Yul/SwitchControlControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ScopedSwitch.lean`, `Bridge/SolidityBridge/Yul/ScopedSwitchControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/NestedSwitch.lean`, `Bridge/SolidityBridge/Yul/NestedSwitchControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/StructuredSwitchJsonControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/StructuredSwitchJsonKernelControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/StructuredSwitchJsonKernelAttachment.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/LoweredWhile{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/NormalFor{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/DirectMemory{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ForSource.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/StructuredFor{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ForPrefixes{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ForCompletion{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/StructuredUnique.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ForReflection{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/P20InterfaceV1{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ForShape{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ScopedFor{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ForCompletionSource.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ScopedForCompletion{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ScopedForReflection{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ScopedForAdequacy{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ScopedForPrefixes{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/ShapeCapacity{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/ExpressionShapes{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/ArithmeticVisitorShapes{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/StatementVisitorShapes{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/WordVisitorShapes{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Backend/PrimitivePackets/CheckedAdd/*` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Interfaces/P16.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/ClzShapes{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/ArityShapes.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/PureVisitorShapes{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/PureAssignmentShapes{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/ScopedVisitorShapes{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/NumericExecution{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/NormalNumericTransport{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/WordExecution{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/NormalWordTransport{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/SignedExecution{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/WhileWordExecution{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/WordForExecution{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/WordBlockExecution.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/WordStructuredCompilation{,Controls}.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryLoopHorizon{Restriction,Cost}*` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/FramedBranch.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/FramedBranchControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/PendingCoupling.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/LifecycleBalancesFit.lean` | [balances-fit.md](yul.d/balances-fit.md) |  |
| `Yul/Views/SourceBalanceExact.lean` | [balances-fit.md](yul.d/balances-fit.md) |  |
| `Yul/Views/Generic/Plan.lean` | [ownership-generic.md](yul.d/ownership-generic.md) |  |
| `Yul/Layout/Instances/Allocation.lean` | [runtime-layout-allocation-instances.md](yul.d/runtime-layout-allocation-instances.md) |  |
| `Examples/YulLayout/InstancesAllocation.lean` | [runtime-layout-allocation-instances.md](yul.d/runtime-layout-allocation-instances.md) |  |
| `Yul/Layout/Alloc.lean` | [runtime-layout-bump-allocation-and-view-laws.md](yul.d/runtime-layout-bump-allocation-and-view-laws.md) |  |
| `Yul/Layout/View.lean` | [runtime-layout-bump-allocation-and-view-laws.md](yul.d/runtime-layout-bump-allocation-and-view-laws.md) |  |
| `Yul/Layout/Laws/Alloc.lean` | [runtime-layout-bump-allocation-and-view-laws.md](yul.d/runtime-layout-bump-allocation-and-view-laws.md) |  |
| `Yul/Layout/Laws.lean` | [runtime-layout-bump-allocation-and-view-laws.md](yul.d/runtime-layout-bump-allocation-and-view-laws.md) |  |
| `Examples/YulLayout/View.lean` | [runtime-layout-bump-allocation-and-view-laws.md](yul.d/runtime-layout-bump-allocation-and-view-laws.md) |  |
| `Yul/Layout/Geometry.lean` | [runtime-layout-geometry-witness.md](yul.d/runtime-layout-geometry-witness.md) |  |
| `Yul/Layout/Geometric.lean` | [runtime-layout-geometry-witness.md](yul.d/runtime-layout-geometry-witness.md) |  |
| `Examples/YulLayout/Geometry.lean` | [runtime-layout-geometry-witness.md](yul.d/runtime-layout-geometry-witness.md) |  |
| `Yul/Layout/Laws/Read.lean` | [runtime-layout-local-read-law.md](yul.d/runtime-layout-local-read-law.md) |  |
| `Examples/YulLayout/LawsRead.lean` | [runtime-layout-local-read-law.md](yul.d/runtime-layout-local-read-law.md) |  |
| `Yul/Layout/Instances/Memory.lean` | [runtime-layout-memory-instances.md](yul.d/runtime-layout-memory-instances.md) |  |
| `Examples/YulLayout/InstancesMemory.lean` | [runtime-layout-memory-instances.md](yul.d/runtime-layout-memory-instances.md) |  |
| `Yul/Layout/Pilot.lean` | [runtime-layout-pilot-correctness.md](yul.d/runtime-layout-pilot-correctness.md) |  |
| `Yul/Layout/Laws/WriteRead.lean` | [runtime-layout-read-after-write-law.md](yul.d/runtime-layout-read-after-write-law.md) |  |
| `Examples/YulLayout/LawsWriteRead.lean` | [runtime-layout-read-after-write-law.md](yul.d/runtime-layout-read-after-write-law.md) |  |
| `Yul/Layout/ScalarPilot.lean` | [runtime-layout-scalar-access-laws.md](yul.d/runtime-layout-scalar-access-laws.md) |  |
| `Examples/YulLayout/ScalarPilot.lean` | [runtime-layout-scalar-access-laws.md](yul.d/runtime-layout-scalar-access-laws.md) |  |
| `Examples/YulLayout/PilotScalar/Frame.lean` | [runtime-layout-scalar-writeback-frame-and-path.md](yul.d/runtime-layout-scalar-writeback-frame-and-path.md) |  |
| `Examples/YulLayout/PilotScalar/Path.lean` | [runtime-layout-scalar-writeback-frame-and-path.md](yul.d/runtime-layout-scalar-writeback-frame-and-path.md) |  |
| `Yul/Layout/Instances/Storage.lean` | [runtime-layout-storage-instances.md](yul.d/runtime-layout-storage-instances.md) |  |
| `Examples/YulLayout/InstancesStorage.lean` | [runtime-layout-storage-instances.md](yul.d/runtime-layout-storage-instances.md) |  |
| `Yul/Layout/Laws/Write.lean` | [runtime-layout-write-laws.md](yul.d/runtime-layout-write-laws.md) |  |
| `Examples/YulLayout/LawsWrite.lean` | [runtime-layout-write-laws.md](yul.d/runtime-layout-write-laws.md) |  |
| `Yul/Composition/SourceCatchBinding.lean` | [source-catch-and-readback.md](yul.d/source-catch-and-readback.md) |  |
| `Yul/Composition/MonetaryLifecycleControls.lean` | [source-catch-and-readback.md](yul.d/source-catch-and-readback.md) |  |
| `Yul/DirtyReadback.lean` | [source-catch-and-readback.md](yul.d/source-catch-and-readback.md) |  |
| `Yul/Checks/DirtyReadbackControls.lean` | [source-catch-and-readback.md](yul.d/source-catch-and-readback.md) |  |
| `Yul/OpcodeSpec.lean` | [v1-arithmetic.md](yul.d/v1-arithmetic.md) |  |
| `Yul/StatefulRun.lean` | [yul-stateful-run.md](yul.d/yul-stateful-run.md) |  |
| `Yul/StatefulImport.lean` | [yul-stateful-run.md](yul.d/yul-stateful-run.md) |  |
| `Examples/Goals/YulAcceptedCompilesWithArtifact/AcceptedEmission.lean` | [yul-topic-accepted-artifact-emission.md](yul.d/yul-topic-accepted-artifact-emission.md) |  |
| `Examples/Goals/YulAcceptedCompilesWithArtifact/AcceptedArtifact.lean` | [yul-topic-accepted-artifact-emission.md](yul.d/yul-topic-accepted-artifact-emission.md) |  |
| `Yul/Compilation/ProducerArtifact.lean` | [yul-topic-accepted-artifact-emission.md](yul.d/yul-topic-accepted-artifact-emission.md) |  |
| `Yul/Views/GenericFlow/Following.lean` | [yul-topic-checked-flow.md](yul.d/yul-topic-checked-flow.md) |  |
| `Yul/Views/GenericFlow/FollowingLaws.lean` | [yul-topic-checked-flow.md](yul.d/yul-topic-checked-flow.md) |  |
| `Yul/Views/GenericFlow/FollowingPlan.lean` | [yul-topic-checked-flow.md](yul.d/yul-topic-checked-flow.md) |  |
| `Yul/Views/GenericFlow/Reads.lean` | [yul-topic-checked-flow.md](yul.d/yul-topic-checked-flow.md) |  |
| `Yul/Views/GenericFlow/Batch.lean` | [yul-topic-checked-flow.md](yul.d/yul-topic-checked-flow.md) |  |
| `Yul/Views/GenericFlow/Banks.lean` | [yul-topic-checked-flow.md](yul.d/yul-topic-checked-flow.md) |  |
| `Yul/Views/MemberDynamicLayout.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/MemberDynamicInitial.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/MemberDynamicGrowth.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/MemberDynamicControls.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/MemberDynamicSequencePrefix.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/MemberDynamicSequenceClear.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/MemberDynamicSequenceRegrow.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/MemberDynamicSequence.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/DynamicJournalPrepare.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/DynamicJournalCaller.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/DynamicJournalChild.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/DynamicJournalControls.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Compilation/CompletionControls.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Compilation/Artifact.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Compilation/ArtifactPreparation.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/Views/SourceGraphEndpoints.lean` | [yul-topic-dynamic-member-layout.md](yul.d/yul-topic-dynamic-member-layout.md) |  |
| `Yul/RawFrameLogic.lean` | [yul-topic-raw-frame-logic.md](yul.d/yul-topic-raw-frame-logic.md) |  |
| `Yul/World/ReturndataByteLoad.lean`, `Yul/World/ReturndataByteLoadControls.lean` | [yul-topic-returndata-byte-loads.md](yul.d/yul-topic-returndata-byte-loads.md) |  |
| `Yul/World/CreationReturnWindow.lean`, `Yul/World/CreationReturnWindowControls.lean` | [yul-topic-returndata-byte-loads.md](yul.d/yul-topic-returndata-byte-loads.md) |  |
| `Yul/World/LoadV2Port.lean` | [yul-topic-returndata-byte-loads.md](yul.d/yul-topic-returndata-byte-loads.md) |  |
| `Yul/Views/ScalarArrayDecode.lean` | [yul-topic-scalar-array-decoding.md](yul.d/yul-topic-scalar-array-decoding.md) |  |
| `Yul/Layout/Main.lean` | [yul-topic-view-correctness.md](yul.d/yul-topic-view-correctness.md) |  |
