<!-- Generated from docs/module-map/memory-operations.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# memory operations module index

Canonical descriptions and source links are in the linked fragments.

| Modules | Canonical fragment | Sources |
|---|---|---|
| `Backend/MemoryOps/Calldata*` | [00-base.md](memory-operations.d/00-base.md) | [the checkpoint boundary](../feature-work/memory-operation-proofs.md) [roadmap-g33-struct-defaults](../feature-work/roadmap-g33-struct-defaults.md) [g18-aggregates](../feature-work/g18-aggregates.md) [memory copies](../feature-work/memory-copies.md) [ABI entry](../feature-work/abi-entry.md) [diamond-try-h8-source-model](../feature-work/diamond-try-h8-source-model.md) [function values](../feature-work/g42-05-function-values.md) [physical-memory-interface](../feature-work/physical-memory-interface.md) |
| `Backend/MemoryOps/StructDefaults/*.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/Aggregates/{ByteParameterControls,ByteParameters,G18ArrayAccess,G18ArrayAccessControls,G18Controls,G18DistinctClient,G18DistinctControls,G18Graph,G18GraphRootControls,G18MappingExpression,G18MappingExpressionControls,G18Memory,G18MemoryClient,G18Physical,G18PhysicalControls,G18ReferenceSequence,G18ScalarMapping,G18ScalarMappingControls,G18SourceMapping,G18SourceMappingControls,G18Storage,G18Storage*}` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryCopies/{CheckedDefault,CheckedDefaultInterface,CheckedReferenceInterface,ControlsV2,HeapContents,HeapContentsInterface,Interface,Interface*,NestedDefaultInterface,NestedDefaults,Premises,PublishedStorage,PublishedStorageInterface,RuntimeArrayInterface,SelectedArrayDefaultInterface,SingletonCopyInterface,SourceInterface,TraversalControls,TraversalFresh,TraversalInterface}` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/AbiEntry/{CompositionInterface,Consumers,EntryComposition,EntryTransport,EnumEntry,Interface,RawFreeTransport,RejectionInterface,WordValidation,WordValidationInterface}` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/AbiEntry/Premises.lean`, `Backend/AbiEntry/Premises/CalldataViews.lean`, `Backend/AbiEntry/Premises/CalldataViewExtensions.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/TryCall/ProducerInterface.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/TryCall/PanicNormalization.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/TryCall/PanicEmitter.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/TryCall/PanicControls.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/FunctionValues/Interface.lean`, `Backend/FunctionValues/Premises.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/FunctionValues/Representation.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/FunctionValues/Execution.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/FunctionValues/Inequality.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/FunctionValues/Controls.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryOps/Physical*` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryOps/{CheckedSnapshot,ContextTransport,CopyMirrorFrame,CopyMirrorSchedule,DisjointOverwrite,HeapSnapshot,Interstage*,IntervalOverwrite,MixedCalldataSequence,Overwrite*,RecaptureRestoration,SequentialSnapshot,SequentialTransport,SliceBounds,SliceExtension,Snapshot,Snapshot*}` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryOps/Source*` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryOps/SourceUint*` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryCopies/*Controls` | [master.md](memory-operations.d/master.md) |  |
| `Backend/MemoryCopies/{AliasBinding,AllocationPanic,CanonicalArray,CanonicalRebind,CanonicalSingleton,CheckedCapture,CheckedFiniteDefault,CheckedFixedMemory,CheckedFixedPathCopy,CheckedFixedStorage,CheckedFixedStoragePath,CheckedMemoryArray,CheckedPathCopy,CheckedReference,CheckedStorageArray,CheckedStoragePath,CopyPaths,DeepCopyContents,DefaultDemand,DefaultSelection,EmptyReferenceMemory,EmptyReferenceStorage,FixedMemoryCopy,FixedPathCopy,FixedStorageCopy,FixedStoragePath,ForwardOverlap,LoadedArray,LoadedSingleton,MemoryCopyDemand,MemoryParentSnapshot,MemoryPathCopy,NestedLocationPipeline,NestedLocationPipelineObservations,NestedMemoryLoop,NestedMemoryParent,NestedMemoryParentDemand,NestedMemoryRows,NestedMemoryTurn,NestedStorageHeader,NestedStorageLoop,NestedStorageParent,NestedStorageTurn,PrimitiveArray,PrimitiveArrayLive,RangeOverlap,RuntimeArrays,RuntimeGrowth,RuntimeLiveArray,RuntimeMemoryArray,RuntimePathArray,RuntimeRebind,RuntimeStorageArray,SelectedArrayDefaults,SingletonCopy,SnapshotPaths,SnapshotTransport,SourceBytes,SourceConstruction,SourceCopyHorizon,SourceDefaultFrames,SourceDefaultHorizon,SourceFields,SourceFramesCore,SourceLeafArrays,SourceNestedBytes,SourceRootCopies,SourceSize,SourceSizeInputs,SourceStorageFrames,SourceStoredElements,SourceStoredFields,SourceStoredFresh,SourceStoredReferences,SourceStrings,StorageMemoryPipeline,TraversalFootprint,TraversalWords,TypedCapture}` | [master.md](memory-operations.d/master.md) |  |
| `Backend/MemoryCopies/*Interface` | [master.md](memory-operations.d/master.md) |  |
| `Backend/MemoryCopies/BudgetedDefaultInterface.lean` | [memory-copies-budget-default.md](memory-operations.d/memory-copies-budget-default.md) |  |
| `Backend/MemoryCopies/BudgetedDefault.lean` | [memory-copies-budget-default.md](memory-operations.d/memory-copies-budget-default.md) |  |
| `Backend/MemoryCopies/BudgetedDefaultControls.lean` | [memory-copies-budget-default.md](memory-operations.d/memory-copies-budget-default.md) |  |
| `Backend/MemoryCopies/BudgetedFiniteInterface.lean` | [memory-copies-budget-finite.md](memory-operations.d/memory-copies-budget-finite.md) |  |
| `Backend/MemoryCopies/BudgetedFinite.lean` | [memory-copies-budget-finite.md](memory-operations.d/memory-copies-budget-finite.md) |  |
| `Backend/MemoryCopies/BudgetedFiniteControls.lean` | [memory-copies-budget-finite.md](memory-operations.d/memory-copies-budget-finite.md) |  |
| `Backend/MemoryCopies/BudgetedReferenceInterface.lean` | [memory-copies-budget-reference.md](memory-operations.d/memory-copies-budget-reference.md) |  |
| `Backend/MemoryCopies/BudgetedReference.lean` | [memory-copies-budget-reference.md](memory-operations.d/memory-copies-budget-reference.md) |  |
| `Backend/MemoryCopies/BudgetedReferenceControls.lean` | [memory-copies-budget-reference.md](memory-operations.d/memory-copies-budget-reference.md) |  |
| `Backend/MemoryCopies/FixedReferenceDeclareInterface.lean` | [memory-copies-fixed-reference-declare.md](memory-operations.d/memory-copies-fixed-reference-declare.md) |  |
| `Backend/MemoryCopies/FixedReferenceDeclare.lean` | [memory-copies-fixed-reference-declare.md](memory-operations.d/memory-copies-fixed-reference-declare.md) |  |
| `Backend/MemoryCopies/FixedReferenceDeclareControls.lean` | [memory-copies-fixed-reference-declare.md](memory-operations.d/memory-copies-fixed-reference-declare.md) |  |
| `Backend/MemoryCopies/FixedReferenceDeclareFrameControls.lean` | [memory-copies-fixed-reference-declare.md](memory-operations.d/memory-copies-fixed-reference-declare.md) |  |
| `Backend/MemoryCopies/FixedReferenceLiveInterface.lean` | [memory-copies-fixed-reference-live.md](memory-operations.d/memory-copies-fixed-reference-live.md) |  |
| `Backend/MemoryCopies/FixedReferenceLive.lean` | [memory-copies-fixed-reference-live.md](memory-operations.d/memory-copies-fixed-reference-live.md) |  |
| `Backend/MemoryCopies/FixedReferenceLiveControls.lean` | [memory-copies-fixed-reference-live.md](memory-operations.d/memory-copies-fixed-reference-live.md) |  |
| `Backend/MemoryCopies/FixedReferenceStorageLoopInterface.lean` | [memory-copies-fixed-reference-loop.md](memory-operations.d/memory-copies-fixed-reference-loop.md) |  |
| `Backend/MemoryCopies/FixedReferenceStorageLoop.lean` | [memory-copies-fixed-reference-loop.md](memory-operations.d/memory-copies-fixed-reference-loop.md) |  |
| `Backend/MemoryCopies/FixedReferenceStorageLoopControls.lean` | [memory-copies-fixed-reference-loop.md](memory-operations.d/memory-copies-fixed-reference-loop.md) |  |
| `Backend/MemoryCopies/FixedReferenceMemoryLoopInterface.lean` | [memory-copies-fixed-reference-memory-loop.md](memory-operations.d/memory-copies-fixed-reference-memory-loop.md) |  |
| `Backend/MemoryCopies/FixedReferenceMemoryRows.lean` | [memory-copies-fixed-reference-memory-loop.md](memory-operations.d/memory-copies-fixed-reference-memory-loop.md) |  |
| `Backend/MemoryCopies/FixedReferenceMemoryLoop.lean` | [memory-copies-fixed-reference-memory-loop.md](memory-operations.d/memory-copies-fixed-reference-memory-loop.md) |  |
| `Backend/MemoryCopies/FixedReferenceMemoryLoopControls.lean` | [memory-copies-fixed-reference-memory-loop.md](memory-operations.d/memory-copies-fixed-reference-memory-loop.md) |  |
| `Backend/MemoryCopies/FixedReferenceMemoryTurnInterface.lean` | [memory-copies-fixed-reference-memory-turn.md](memory-operations.d/memory-copies-fixed-reference-memory-turn.md) |  |
| `Backend/MemoryCopies/FixedReferenceMemoryTurn.lean` | [memory-copies-fixed-reference-memory-turn.md](memory-operations.d/memory-copies-fixed-reference-memory-turn.md) |  |
| `Backend/MemoryCopies/FixedReferenceMemoryTurnControls.lean` | [memory-copies-fixed-reference-memory-turn.md](memory-operations.d/memory-copies-fixed-reference-memory-turn.md) |  |
| `Backend/MemoryCopies/FixedReferenceStorageParentInterface.lean` | [memory-copies-fixed-reference-parent.md](memory-operations.d/memory-copies-fixed-reference-parent.md) |  |
| `Backend/MemoryCopies/FixedReferenceStorageParent.lean` | [memory-copies-fixed-reference-parent.md](memory-operations.d/memory-copies-fixed-reference-parent.md) |  |
| `Backend/MemoryCopies/FixedReferenceStorageParentControls.lean` | [memory-copies-fixed-reference-parent.md](memory-operations.d/memory-copies-fixed-reference-parent.md) |  |
| `Backend/MemoryCopies/FixedReferencePathCopyInterface.lean` | [memory-copies-fixed-reference-path-copy.md](memory-operations.d/memory-copies-fixed-reference-path-copy.md) |  |
| `Backend/MemoryCopies/FixedReferencePathCopy.lean` | [memory-copies-fixed-reference-path-copy.md](memory-operations.d/memory-copies-fixed-reference-path-copy.md) |  |
| `Backend/MemoryCopies/FixedReferencePathCopyControls.lean` | [memory-copies-fixed-reference-path-copy.md](memory-operations.d/memory-copies-fixed-reference-path-copy.md) |  |
| `Backend/MemoryCopies/FixedReferencePathInterface.lean` | [memory-copies-fixed-reference-path.md](memory-operations.d/memory-copies-fixed-reference-path.md) |  |
| `Backend/MemoryCopies/FixedReferencePath.lean` | [memory-copies-fixed-reference-path.md](memory-operations.d/memory-copies-fixed-reference-path.md) |  |
| `Backend/MemoryCopies/FixedReferencePathControls.lean` | [memory-copies-fixed-reference-path.md](memory-operations.d/memory-copies-fixed-reference-path.md) |  |
| `Backend/MemoryCopies/FixedReferenceRebindInterface.lean` | [memory-copies-fixed-reference-rebind.md](memory-operations.d/memory-copies-fixed-reference-rebind.md) |  |
| `Backend/MemoryCopies/FixedReferenceRebind.lean` | [memory-copies-fixed-reference-rebind.md](memory-operations.d/memory-copies-fixed-reference-rebind.md) |  |
| `Backend/MemoryCopies/FixedReferenceRebindControls.lean` | [memory-copies-fixed-reference-rebind.md](memory-operations.d/memory-copies-fixed-reference-rebind.md) |  |
| `Backend/MemoryCopies/FixedReferenceStorageTurnInterface.lean` | [memory-copies-fixed-reference-turn.md](memory-operations.d/memory-copies-fixed-reference-turn.md) |  |
| `Backend/MemoryCopies/FixedReferenceStorageTurn.lean` | [memory-copies-fixed-reference-turn.md](memory-operations.d/memory-copies-fixed-reference-turn.md) |  |
| `Backend/MemoryCopies/FixedReferenceStorageTurnControls.lean` | [memory-copies-fixed-reference-turn.md](memory-operations.d/memory-copies-fixed-reference-turn.md) |  |
| `Backend/MemoryCopies/GuardedDefaultDeclarationInterface.lean` | [memory-copies-guarded-declaration.md](memory-operations.d/memory-copies-guarded-declaration.md) |  |
| `Backend/MemoryCopies/GuardedDefaultDeclaration.lean` | [memory-copies-guarded-declaration.md](memory-operations.d/memory-copies-guarded-declaration.md) |  |
| `Backend/MemoryCopies/GuardedDefaultDeclarationControls.lean` | [memory-copies-guarded-declaration.md](memory-operations.d/memory-copies-guarded-declaration.md) |  |
| `Backend/MemoryCopies/NestedLivePipelineInterface.lean` | [memory-copies-nested-live-pipeline.md](memory-operations.d/memory-copies-nested-live-pipeline.md) |  |
| `Backend/MemoryCopies/NestedLivePipeline.lean` | [memory-copies-nested-live-pipeline.md](memory-operations.d/memory-copies-nested-live-pipeline.md) |  |
| `Backend/MemoryCopies/NestedLivePipelineControls.lean` | [memory-copies-nested-live-pipeline.md](memory-operations.d/memory-copies-nested-live-pipeline.md) |  |
| `Backend/MemoryCopies/NestedMemoryPathFrameInterface.lean` | [memory-copies-nested-memory-path-frame.md](memory-operations.d/memory-copies-nested-memory-path-frame.md) |  |
| `Backend/MemoryCopies/NestedMemoryPathFrame.lean` | [memory-copies-nested-memory-path-frame.md](memory-operations.d/memory-copies-nested-memory-path-frame.md) |  |
| `Backend/MemoryCopies/NestedMemoryPathInterface.lean` | [memory-copies-nested-memory-path.md](memory-operations.d/memory-copies-nested-memory-path.md) |  |
| `Backend/MemoryCopies/NestedMemoryPath.lean` | [memory-copies-nested-memory-path.md](memory-operations.d/memory-copies-nested-memory-path.md) |  |
| `Backend/MemoryCopies/NestedMemoryPathControls.lean` | [memory-copies-nested-memory-path.md](memory-operations.d/memory-copies-nested-memory-path.md) |  |
| `Backend/MemoryCopies/NestedStorageLiveInterface.lean` | [memory-copies-nested-storage-live.md](memory-operations.d/memory-copies-nested-storage-live.md) |  |
| `Backend/MemoryCopies/NestedStorageLive.lean` | [memory-copies-nested-storage-live.md](memory-operations.d/memory-copies-nested-storage-live.md) |  |
| `Backend/MemoryCopies/NestedStorageLiveControls.lean` | [memory-copies-nested-storage-live.md](memory-operations.d/memory-copies-nested-storage-live.md) |  |
| `Backend/MemoryCopies/NestedStoragePathInterface.lean` | [memory-copies-nested-storage-path.md](memory-operations.d/memory-copies-nested-storage-path.md) |  |
| `Backend/MemoryCopies/NestedStoragePath.lean` | [memory-copies-nested-storage-path.md](memory-operations.d/memory-copies-nested-storage-path.md) |  |
| `Backend/MemoryCopies/NestedStoragePathControls.lean` | [memory-copies-nested-storage-path.md](memory-operations.d/memory-copies-nested-storage-path.md) |  |
| `Backend/MemoryCopies/ReferenceDefaultDemandInterface.lean` | [memory-copies-reference-demand.md](memory-operations.d/memory-copies-reference-demand.md) |  |
| `Backend/MemoryCopies/ReferenceDefaultDemand.lean` | [memory-copies-reference-demand.md](memory-operations.d/memory-copies-reference-demand.md) |  |
| `Backend/MemoryCopies/ReferenceDefaultDemandControls.lean` | [memory-copies-reference-demand.md](memory-operations.d/memory-copies-reference-demand.md) |  |
| `Backend/MemoryCopies/SelectedDefaultDemandInterface.lean` | [memory-copies-selected-demand.md](memory-operations.d/memory-copies-selected-demand.md) |  |
| `Backend/MemoryCopies/SelectedDefaultDemand.lean` | [memory-copies-selected-demand.md](memory-operations.d/memory-copies-selected-demand.md) |  |
| `Backend/MemoryCopies/SelectedDefaultDemandControls.lean` | [memory-copies-selected-demand.md](memory-operations.d/memory-copies-selected-demand.md) |  |
| `Backend/MemoryCopies/SnapshotRestoreInterface.lean` | [memory-copies-snapshot-restore.md](memory-operations.d/memory-copies-snapshot-restore.md) |  |
| `Backend/MemoryCopies/SnapshotRestore.lean` | [memory-copies-snapshot-restore.md](memory-operations.d/memory-copies-snapshot-restore.md) |  |
| `Backend/MemoryCopies/SnapshotRestoreControls.lean` | [memory-copies-snapshot-restore.md](memory-operations.d/memory-copies-snapshot-restore.md) |  |
| `Backend/MemoryCopies/StorageRoundTripInterface.lean` | [memory-copies-storage-round-trip.md](memory-operations.d/memory-copies-storage-round-trip.md) |  |
| `Backend/MemoryCopies/StorageRoundTrip.lean` | [memory-copies-storage-round-trip.md](memory-operations.d/memory-copies-storage-round-trip.md) |  |
| `Backend/MemoryCopies/StorageRoundTripControls.lean` | [memory-copies-storage-round-trip.md](memory-operations.d/memory-copies-storage-round-trip.md) |  |
| `Evm/MemoryLoopHorizonControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Evm/MemoryLoopHorizonAllocControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Evm/MemoryLoopFiniteHorizonControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Backend/Aggregates/{Bool*,ByteSliceControls,ByteSlices,IntegerArrays,IntegerReadBoundaryWitness}` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Source/CalldataLayout.lean`, `Source/CalldataAggregates.lean`, `Backend/Aggregates/NestedCalldataControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Source/CalldataCopy.lean`, `Backend/Aggregates/CalldataCopyControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Source/CalldataCopyAccess.lean`, `Backend/Aggregates/CalldataCopyAccessControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Source/MemoryLocalDelete.lean`, `Backend/Aggregates/MemoryLocalDeleteControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Backend/Executable/{ConstructorFrameSelection,ConstructorFrameSelectionAudit,ConstructorInitialization,Creation*}` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
