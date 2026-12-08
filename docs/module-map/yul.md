<!-- Generated from docs/module-map/yul.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# yul module index

Canonical descriptions and source links are in the linked fragments.

| Modules | Canonical fragment | Sources |
|---|---|---|
| `Yul.lean`, `Yul/Words.lean`, `Yul/Builtins.lean`, `Yul/Syntax.lean`, `Yul/ExpressionCheck.lean` | [00-base.md](yul.d/00-base.md) | [VY1](../feature-work/inline-assembly-vy1.md) [VY2](../feature-work/yul-physical-memory.md) [VY3](../feature-work/inline-assembly-vy3.md) [VY4](../feature-work/inline-assembly-vy4.md) [VY5](../feature-work/vy5-composition.md) [lane](../feature-work/inline-assembly-vy3.md) |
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
| `Yul/Views/NominalInventory.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/NominalInventoryControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/NominalInventoryLaws.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ControlCompleteness.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/ControlRealization.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/QuotientControl.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/QuotientControlControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/QuotientSelection.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/SelfDestructBuiltin.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/SelfDestructBuiltinControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Checks/LocalBoolDivergence.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Checks/LocalBoolWhile.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/LocalBoolDivergence.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/LocalBoolWhile.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Checks/LocalBoolFor.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/LocalBoolFor.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/BranchModel.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Bridge/SolidityBridge/Yul/BranchModelControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/RetainedLocalAlias.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/RetainedLocalAliasControls.lean` | [00-base.md](yul.d/00-base.md) |  |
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
| `Yul/Compilation/P20InterfaceV1.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/P20InterfaceV1Controls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Backend/PrimitivePackets/CheckedAdd/Agreement.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Backend/PrimitivePackets/CheckedAdd/Controls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Backend/PrimitivePackets/CheckedAdd/Selected.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Backend/PrimitivePackets/CheckedAdd/Source.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Backend/PrimitivePackets/CheckedAdd/Target.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Interfaces/P16.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/RetainedLocalAliasImage.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/RetainedLocalAliasImageControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Checks/LocalBoolDoWhile.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/LocalBoolDoWhile.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/RetainedCallerCoverage.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/RetainedCallerCoverageControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/ShapeCapacity.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/ShapeCapacityControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/CreationReturnWindow.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/CreationReturnWindowControls.lean` | [00-base.md](yul.d/00-base.md) |  |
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
| `Yul/Checks/LocalBoolDoDivergence.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/LocalBoolDoDivergence.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/RetainedCallerHeaders.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/RetainedCallerHeadersControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/FramedWordLowering.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/FramedWordLoweringControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/ReturndataByteLoad.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/ReturndataByteLoadControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/RetainedLiveCoverage.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Views/RetainedLiveCoverageControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/FramedControl.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/FramedControlControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/TerminalBuiltin.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/TerminalBuiltinControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Checks/LocalBoolUnchecked.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/LocalBoolUnchecked.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Checks/LocalBoolRepresentation.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/LocalBoolRepresentation.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryLoopHorizonRestriction.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryLoopHorizonRestrictionControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/FramedBranch.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/FramedBranchControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/PendingCoupling.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Checks/LocalBoolControlRepresentation.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/LocalBoolControlRepresentation.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryLoopHorizonCost.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryLoopHorizonCostControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/FramedConditional.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/FramedConditionalControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Checks/LocalBoolItemRepresentation.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/LocalBoolItemRepresentation.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryLoopHorizonCostGrowth.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Evm/MemoryLoopHorizonCostGrowthControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/NormalFramedTransport.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/Compilation/NormalFramedTransportControls.lean` | [00-base.md](yul.d/00-base.md) |  |
| `Yul/World/LifecycleBalancesFit.lean` | [balances-fit.md](yul.d/balances-fit.md) |  |
| `Yul/Views/SourceBalanceExact.lean` | [balances-fit.md](yul.d/balances-fit.md) |  |
| `Yul/Views/Generic/Plan.lean` | [ownership-generic.md](yul.d/ownership-generic.md) |  |
| `Yul/Views/GenericFlow/Following.lean` | [t1-views-flow-reads.md](yul.d/t1-views-flow-reads.md) |  |
| `Yul/Views/GenericFlow/FollowingLaws.lean` | [t1-views-flow-reads.md](yul.d/t1-views-flow-reads.md) |  |
| `Yul/Views/GenericFlow/FollowingPlan.lean` | [t1-views-flow-reads.md](yul.d/t1-views-flow-reads.md) |  |
| `Yul/Views/GenericFlow/Reads.lean` | [t1-views-flow-reads.md](yul.d/t1-views-flow-reads.md) |  |
| `Yul/Views/GenericFlow/Batch.lean` | [t1-views-flow-reads.md](yul.d/t1-views-flow-reads.md) |  |
| `Yul/Views/GenericFlow/Banks.lean` | [t1-views-flow-reads.md](yul.d/t1-views-flow-reads.md) |  |
| `Yul/OpcodeSpec.lean` | [v1-arithmetic.md](yul.d/v1-arithmetic.md) |  |
| `Yul/RawFrameLogic.lean` | [vy1-raw-frame-logic.md](yul.d/vy1-raw-frame-logic.md) |  |
| `Yul/Views/MemberDynamicLayout.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/MemberDynamicInitial.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/MemberDynamicGrowth.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/MemberDynamicControls.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/MemberDynamicSequencePrefix.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/MemberDynamicSequenceClear.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/MemberDynamicSequenceRegrow.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/MemberDynamicSequence.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/DynamicJournalPrepare.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/DynamicJournalCaller.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/DynamicJournalChild.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/DynamicJournalControls.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Compilation/CompletionControls.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Compilation/Artifact.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Compilation/ArtifactPreparation.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/Views/SourceGraphEndpoints.lean` | [vy2-physical-help.md](yul.d/vy2-physical-help.md) |  |
| `Yul/World/ReturndataByteLoad.lean`, `Yul/World/ReturndataByteLoadControls.lean` | [vy4-world.md](yul.d/vy4-world.md) |  |
| `Yul/World/CreationReturnWindow.lean`, `Yul/World/CreationReturnWindowControls.lean` | [vy4-world.md](yul.d/vy4-world.md) |  |
| `Yul/World/LoadV2Port.lean` | [vy4-world.md](yul.d/vy4-world.md) |  |
| `Yul/Composition/SourceCatchBinding.lean` | [vy5-composition.md](yul.d/vy5-composition.md) | [`tests/evm-reference/dirty-locals.json`](https://github.com/SolidiKeY/solidity-lean-coord/blob/b439c8cb656bec288415675d92884626ef965492/evidence/plan-x1e-classify-rest-1116/x1e-classify-rest/tests/evm-reference/dirty-locals.json) |
| `Yul/Composition/MonetaryLifecycleControls.lean` | [vy5-composition.md](yul.d/vy5-composition.md) |  |
| `Yul/DirtyReadback.lean` | [vy5-composition.md](yul.d/vy5-composition.md) |  |
| `Yul/Checks/DirtyReadbackControls.lean` | [vy5-composition.md](yul.d/vy5-composition.md) |  |
| `Examples/Goals/YulAcceptedCompilesWithArtifact/AcceptedEmission.lean` | [y1-yul-artifact-producers.md](yul.d/y1-yul-artifact-producers.md) |  |
| `Examples/Goals/YulAcceptedCompilesWithArtifact/AcceptedArtifact.lean` | [y1-yul-artifact-producers.md](yul.d/y1-yul-artifact-producers.md) |  |
| `Yul/Compilation/ProducerArtifact.lean` | [y1-yul-artifact-producers.md](yul.d/y1-yul-artifact-producers.md) |  |
| `Yul/Layout/Geometry.lean` | [yl1-yul-layout-witness.md](yul.d/yl1-yul-layout-witness.md) |  |
| `Yul/Layout/Geometric.lean` | [yl1-yul-layout-witness.md](yul.d/yl1-yul-layout-witness.md) |  |
| `Examples/YulLayout/Geometry.lean` | [yl1-yul-layout-witness.md](yul.d/yl1-yul-layout-witness.md) |  |
| `Yul/Layout/Laws/Read.lean` | [yl2-read.md](yul.d/yl2-read.md) |  |
| `Examples/YulLayout/LawsRead.lean` | [yl2-read.md](yul.d/yl2-read.md) |  |
| `Yul/Layout/Laws/Write.lean` | [yl2-write.md](yul.d/yl2-write.md) |  |
| `Examples/YulLayout/LawsWrite.lean` | [yl2-write.md](yul.d/yl2-write.md) |  |
| `Yul/Layout/Laws/WriteRead.lean` | [yl3-yul-layout-write-read.md](yul.d/yl3-yul-layout-write-read.md) |  |
| `Examples/YulLayout/LawsWriteRead.lean` | [yl3-yul-layout-write-read.md](yul.d/yl3-yul-layout-write-read.md) |  |
| `Yul/Layout/Alloc.lean` | [yl4-yul-layout-alloc.md](yul.d/yl4-yul-layout-alloc.md) |  |
| `Yul/Layout/View.lean` | [yl4-yul-layout-alloc.md](yul.d/yl4-yul-layout-alloc.md) |  |
| `Yul/Layout/Laws/Alloc.lean` | [yl4-yul-layout-alloc.md](yul.d/yl4-yul-layout-alloc.md) |  |
| `Yul/Layout/Laws.lean` | [yl4-yul-layout-alloc.md](yul.d/yl4-yul-layout-alloc.md) |  |
| `Examples/YulLayout/View.lean` | [yl4-yul-layout-alloc.md](yul.d/yl4-yul-layout-alloc.md) |  |
| `Yul/Layout/ScalarPilot.lean` | [yl5-yul-layout-scalar-pilot.md](yul.d/yl5-yul-layout-scalar-pilot.md) |  |
| `Examples/YulLayout/ScalarPilot.lean` | [yl5-yul-layout-scalar-pilot.md](yul.d/yl5-yul-layout-scalar-pilot.md) |  |
| `Yul/Layout/Instances/Allocation.lean` | [yl6a-yul-layout-instances-alloc.md](yul.d/yl6a-yul-layout-instances-alloc.md) |  |
| `Examples/YulLayout/InstancesAllocation.lean` | [yl6a-yul-layout-instances-alloc.md](yul.d/yl6a-yul-layout-instances-alloc.md) |  |
| `Yul/Layout/Instances/Memory.lean` | [yl6m-yul-layout-instances-memory.md](yul.d/yl6m-yul-layout-instances-memory.md) |  |
| `Examples/YulLayout/InstancesMemory.lean` | [yl6m-yul-layout-instances-memory.md](yul.d/yl6m-yul-layout-instances-memory.md) |  |
| `Yul/Layout/Instances/Storage.lean` | [yl6s-yul-layout-instances-storage.md](yul.d/yl6s-yul-layout-instances-storage.md) |  |
| `Examples/YulLayout/InstancesStorage.lean` | [yl6s-yul-layout-instances-storage.md](yul.d/yl6s-yul-layout-instances-storage.md) |  |
| `Yul/Layout/Pilot.lean` | [yl7-yul-layout-pilot-close.md](yul.d/yl7-yul-layout-pilot-close.md) |  |
| `Examples/YulLayout/PilotScalar/Frame.lean` | [yl8-yul-layout-scalar-rederive.md](yul.d/yl8-yul-layout-scalar-rederive.md) |  |
| `Examples/YulLayout/PilotScalar/Path.lean` | [yl8-yul-layout-scalar-rederive.md](yul.d/yl8-yul-layout-scalar-rederive.md) |  |
| `Yul/StatefulRun.lean` | [yul-stateful-run.md](yul.d/yul-stateful-run.md) |  |
| `Yul/StatefulImport.lean` | [yul-stateful-run.md](yul.d/yul-stateful-run.md) |  |
| `Yul/Views/ScalarArrayDecode.lean` | [yv2-scalar.md](yul.d/yv2-scalar.md) |  |
| `Yul/Layout/Main.lean` | [yv3-yul-layout-close.md](yul.d/yv3-yul-layout-close.md) |  |
