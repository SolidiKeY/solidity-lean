<!-- Generated from docs/module-map/memory-operations.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# memory operations module index

Canonical descriptions and source links are in the linked fragments.

| Modules | Canonical fragment | Sources |
|---|---|---|
| `Backend/MemoryOps/Calldata*` | [00-base.md](memory-operations.d/00-base.md) | [the checkpoint boundary](../feature-work/memory-operation-proofs.md) [roadmap-g33-struct-defaults](../feature-work/roadmap-g33-struct-defaults.md) [g18-aggregates](../feature-work/g18-aggregates.md) [memory copies](../feature-work/memory-copies.md) [ABI entry](../feature-work/abi-entry.md) [physical-memory-interface](../feature-work/physical-memory-interface.md) |
| `Backend/MemoryOps/StructDefaults/*.lean` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/Aggregates/{ByteParameterControls,ByteParameters,G18ArrayAccess,G18ArrayAccessControls,G18Controls,G18DistinctClient,G18DistinctControls,G18Graph,G18GraphRootControls,G18MappingExpression,G18MappingExpressionControls,G18Memory,G18MemoryClient,G18Physical,G18PhysicalControls,G18ReferenceSequence,G18ScalarMapping,G18ScalarMappingControls,G18SourceMapping,G18SourceMappingControls,G18Storage,G18Storage*}` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryCopies/{CheckedDefault,CheckedDefaultInterface,CheckedReferenceInterface,ControlsV2,HeapContents,HeapContentsInterface,Interface,Interface*,NestedDefaultInterface,NestedDefaults,Premises,PublishedStorage,PublishedStorageInterface,RuntimeArrayInterface,SelectedArrayDefaultInterface,SingletonCopyInterface,SourceInterface,TraversalControls,TraversalFresh,TraversalInterface}` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/AbiEntry/{CompositionInterface,Consumers,EntryComposition,EntryTransport,EnumEntry,Interface,RawFreeTransport,RejectionInterface,WordValidation,WordValidationInterface}` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryOps/Physical*` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryOps/{CheckedSnapshot,ContextTransport,CopyMirrorFrame,CopyMirrorSchedule,DisjointOverwrite,HeapSnapshot,Interstage*,IntervalOverwrite,MixedCalldataSequence,Overwrite*,RecaptureRestoration,SequentialSnapshot,SequentialTransport,SliceBounds,SliceExtension,Snapshot,Snapshot*}` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryOps/Source*` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryOps/SourceUint*` | [00-base.md](memory-operations.d/00-base.md) |  |
| `Backend/MemoryCopies/*Controls` | [master.md](memory-operations.d/master.md) |  |
| `Backend/MemoryCopies/{AliasBinding,AllocationPanic,CanonicalArray,CanonicalRebind,CanonicalSingleton,CheckedCapture,CheckedFiniteDefault,CheckedFixedMemory,CheckedFixedPathCopy,CheckedFixedStorage,CheckedFixedStoragePath,CheckedMemoryArray,CheckedPathCopy,CheckedReference,CheckedStorageArray,CheckedStoragePath,CopyPaths,DeepCopyContents,DefaultDemand,DefaultSelection,EmptyReferenceMemory,EmptyReferenceStorage,FixedMemoryCopy,FixedPathCopy,FixedStorageCopy,FixedStoragePath,ForwardOverlap,LoadedArray,LoadedSingleton,MemoryCopyDemand,MemoryParentSnapshot,MemoryPathCopy,NestedLocationPipeline,NestedLocationPipelineObservations,NestedMemoryLoop,NestedMemoryParent,NestedMemoryParentDemand,NestedMemoryRows,NestedMemoryTurn,NestedStorageHeader,NestedStorageLoop,NestedStorageParent,NestedStorageTurn,PrimitiveArray,PrimitiveArrayLive,RangeOverlap,RuntimeArrays,RuntimeGrowth,RuntimeLiveArray,RuntimeMemoryArray,RuntimePathArray,RuntimeRebind,RuntimeStorageArray,SelectedArrayDefaults,SingletonCopy,SnapshotPaths,SnapshotTransport,SourceBytes,SourceConstruction,SourceCopyHorizon,SourceDefaultFrames,SourceDefaultHorizon,SourceFields,SourceFramesCore,SourceLeafArrays,SourceNestedBytes,SourceRootCopies,SourceSize,SourceSizeInputs,SourceStorageFrames,SourceStoredElements,SourceStoredFields,SourceStoredFresh,SourceStoredReferences,SourceStrings,StorageMemoryPipeline,TraversalFootprint,TraversalWords,TypedCapture}` | [master.md](memory-operations.d/master.md) |  |
| `Backend/MemoryCopies/*Interface` | [master.md](memory-operations.d/master.md) |  |
| — | [memory-copies-budget-default.md](memory-operations.d/memory-copies-budget-default.md) |  |
| — | [memory-copies-budget-finite.md](memory-operations.d/memory-copies-budget-finite.md) |  |
| — | [memory-copies-budget-reference.md](memory-operations.d/memory-copies-budget-reference.md) |  |
| — | [memory-copies-fixed-reference-declare.md](memory-operations.d/memory-copies-fixed-reference-declare.md) |  |
| — | [memory-copies-fixed-reference-live.md](memory-operations.d/memory-copies-fixed-reference-live.md) |  |
| — | [memory-copies-fixed-reference-loop.md](memory-operations.d/memory-copies-fixed-reference-loop.md) |  |
| — | [memory-copies-fixed-reference-memory-loop.md](memory-operations.d/memory-copies-fixed-reference-memory-loop.md) |  |
| — | [memory-copies-fixed-reference-memory-turn.md](memory-operations.d/memory-copies-fixed-reference-memory-turn.md) |  |
| — | [memory-copies-fixed-reference-parent.md](memory-operations.d/memory-copies-fixed-reference-parent.md) |  |
| — | [memory-copies-fixed-reference-path-copy.md](memory-operations.d/memory-copies-fixed-reference-path-copy.md) |  |
| — | [memory-copies-fixed-reference-path.md](memory-operations.d/memory-copies-fixed-reference-path.md) |  |
| — | [memory-copies-fixed-reference-rebind.md](memory-operations.d/memory-copies-fixed-reference-rebind.md) |  |
| — | [memory-copies-fixed-reference-turn.md](memory-operations.d/memory-copies-fixed-reference-turn.md) |  |
| — | [memory-copies-guarded-declaration.md](memory-operations.d/memory-copies-guarded-declaration.md) |  |
| — | [memory-copies-nested-live-pipeline.md](memory-operations.d/memory-copies-nested-live-pipeline.md) |  |
| — | [memory-copies-nested-memory-path-frame.md](memory-operations.d/memory-copies-nested-memory-path-frame.md) |  |
| — | [memory-copies-nested-memory-path.md](memory-operations.d/memory-copies-nested-memory-path.md) |  |
| — | [memory-copies-nested-storage-live.md](memory-operations.d/memory-copies-nested-storage-live.md) |  |
| — | [memory-copies-nested-storage-path.md](memory-operations.d/memory-copies-nested-storage-path.md) |  |
| — | [memory-copies-reference-demand.md](memory-operations.d/memory-copies-reference-demand.md) |  |
| — | [memory-copies-selected-demand.md](memory-operations.d/memory-copies-selected-demand.md) |  |
| — | [memory-copies-snapshot-restore.md](memory-operations.d/memory-copies-snapshot-restore.md) |  |
| — | [memory-copies-storage-round-trip.md](memory-operations.d/memory-copies-storage-round-trip.md) |  |
| `Backend/Aggregates/{Bool*,ByteSliceControls,ByteSlices,IntegerArrays,IntegerReadBoundaryWitness}` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Source/CalldataLayout.lean`, `Source/CalldataAggregates.lean`, `Backend/Aggregates/NestedCalldataControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Source/CalldataCopy.lean`, `Backend/Aggregates/CalldataCopyControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Source/CalldataCopyAccess.lean`, `Backend/Aggregates/CalldataCopyAccessControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Source/MemoryLocalDelete.lean`, `Backend/Aggregates/MemoryLocalDeleteControls.lean` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
| `Backend/Executable/{ConstructorFrameSelection,ConstructorFrameSelectionAudit,ConstructorInitialization,Creation*}` | [v14-payments-bytecode-help.md](memory-operations.d/v14-payments-bytecode-help.md) |  |
