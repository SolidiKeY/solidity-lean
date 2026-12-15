<!-- fragment-relative-links -->

# Storage operations

| Modules | Purpose |
|---|---|
| `Backend/StorageOps/{CommonPrefix,Commutation,CopyTransport,LayoutAccess,LoopLaws,LoopLawsControls,NumericTraversal,OutputRootComplete,PathOperations,PathRepresentation,PrefixLaws,ProducerInterface,ProducerInterfaceControls,RecursiveClear,RecursiveCopy,RecursivePop,RepresentedOperations,RuntimeCopyComposition,RuntimeCopyRepeat,StackWordWrite,TargetArrayClear,TargetArrayCopy,TargetArrayRepeat,TargetOperations,TargetSelfCopy,Traversal}` | Runtime storage graph copy, clear and pop equal to `Value.overlay`, with prefix and path commutation. See [V10](../../feature-work/roadmap-v10-storage-operations.md). |
| `Lowering/StorageOps/{SourceArray*,SourceBool*,SourceByteStorageClear,SourceByteStorageCopy,SourceByteStorageCopyControls,SourceByteStoragePrepared,SourceByteStoragePreparedControls,SourceCopy*,SourceFixed*,SourceInt*,SourceMappingDelete,SourceNestedByteCapture,SourceNestedByteCaptureControls,SourceReadFrames,SourceScalarDeleteLog,SourceSelfCopy,SourceSignedStorageCopyTarget,SourceSignedStorageCopyTargetControls,SourceStorage*,SourceTwo*,SourceWord*,SourceWriteRollback,SourceWriteRollbackControls,TwoClearRepresentationControls}` | Source storage-operation laws and clients above the core, independent of the whole pipeline. |
| Other `Backend/StorageOps/*.lean`, `*Controls.lean` | Lifecycles, snapshots, cycles, fixed/nested targets; inhabited fixtures and counterexamples. |
