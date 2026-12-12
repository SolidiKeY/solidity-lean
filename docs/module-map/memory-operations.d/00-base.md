# Memory operation proof components
These modules retain explicit Source/heap/word representation premises. Their presence does not establish frontend admission or physical EVM correspondence; see [the checkpoint boundary](../feature-work/memory-operation-proofs.md).

| Module | Holds |
|---|---|
| `Backend/MemoryOps/Calldata*` | Calldata reads, children, sequences and transfers into memory. |
| `Backend/MemoryOps/StructDefaults/*.lean` | Finite struct defaults: pair and nested struct `zeroVal`, intrinsic default allocation and compiled `DefaultPlan` runs, with controls ([roadmap-g33-struct-defaults](../feature-work/roadmap-g33-struct-defaults.md)). |
| `Backend/Aggregates/{ByteParameterControls,ByteParameters,G18ArrayAccess,G18ArrayAccessControls,G18Controls,G18DistinctClient,G18DistinctControls,G18Graph,G18GraphRootControls,G18MappingExpression,G18MappingExpressionControls,G18Memory,G18MemoryClient,G18Physical,G18PhysicalControls,G18ReferenceSequence,G18ScalarMapping,G18ScalarMappingControls,G18SourceMapping,G18SourceMappingControls,G18Storage,G18Storage*}` | Aggregate groundwork: calldata and memory `bytes`/`string`, path and field typing. See [g18-aggregates](../feature-work/g18-aggregates.md). |
| `Backend/MemoryCopies/{CheckedDefault,CheckedDefaultInterface,CheckedReferenceInterface,ControlsV2,HeapContents,HeapContentsInterface,Interface,Interface*,NestedDefaultInterface,NestedDefaults,Premises,PublishedStorage,PublishedStorageInterface,RuntimeArrayInterface,SelectedArrayDefaultInterface,SingletonCopyInterface,SourceInterface,TraversalControls,TraversalFresh,TraversalInterface}` | Memory-copy certificate signatures and producer boundaries: defaults, allocation panic, aliases and location steps. See [memory copies](../feature-work/memory-copies.md). |
| `Backend/AbiEntry/{CompositionInterface,Consumers,EntryComposition,EntryTransport,EnumEntry,Interface,RawFreeTransport,RejectionInterface,WordValidation,WordValidationInterface}` | ABI-entry source-boundary obligations: raw entry recursion, fuel, head extent and allocation cursor. See [ABI entry](../feature-work/abi-entry.md). |
| `Backend/AbiEntry/Premises.lean`, `Backend/AbiEntry/Premises/CalldataViews.lean`, `Backend/AbiEntry/Premises/CalldataViewExtensions.lean` | Pending overlapping-calldata-view and producer premises; no instances. |
| `Backend/TryCall/ProducerInterface.lean` | Typed obligations for checked try-call emitters (see [diamond-try-h8-source-model](../feature-work/diamond-try-h8-source-model.md)). |
| `Backend/TryCall/PanicNormalization.lean` | Known-self Panic normalization for the checked try-call specialization. |
| `Backend/TryCall/PanicEmitter.lean` | Checked core emitter for the bounded known-self Panic source. |
| `Backend/TryCall/PanicControls.lean` | Represented positive and negative entries for the same checked emitter. |
| `Backend/FunctionValues/Interface.lean`, `Backend/FunctionValues/Premises.lean` | External function value boundary and declared-call premises (see [function values](../feature-work/g42-05-function-values.md)). |
| `Backend/FunctionValues/Representation.lean` | Runtime words reuse the 24-byte source codec. |
| `Backend/FunctionValues/Execution.lean` | Actual `Evm.run` observations for the low-192-bit convention. |
| `Backend/FunctionValues/Inequality.lean` | External-function inequality via actual EQ/ISZERO and the source key. |
| `Backend/FunctionValues/Controls.lean` | Inhabited source/compiled value controls. |
| `Backend/MemoryOps/Physical*` | Physical memory: byte and pointer frames, materialization, stores and world unwinding. See [physical-memory-interface](../feature-work/physical-memory-interface.md). |
| `Backend/MemoryOps/{CheckedSnapshot,ContextTransport,CopyMirrorFrame,CopyMirrorSchedule,DisjointOverwrite,HeapSnapshot,Interstage*,IntervalOverwrite,MixedCalldataSequence,Overwrite*,RecaptureRestoration,SequentialSnapshot,SequentialTransport,SliceBounds,SliceExtension,Snapshot,Snapshot*}` | Memory snapshots, overwrites, interstage correspondence and slice bounds for the memory operations. |
| `Backend/MemoryOps/Source*` | Source memory statements: declarations, assignments, aliases, deletes, struct and calldata slices, with controls. |
| `Backend/MemoryOps/SourceUint*` | Source uint memory operations: fixed arrays, aliases, slices, references, deletes and compound updates, with controls. |
