# Compiler transport proof components

Scoped intrinsic-program and abstract-machine results; see [their boundary](../feature-work/compiler-transport-proofs.md).

| Module | Holds |
|---|---|
| `Backend/Passes/{BitwiseValueContext,BitwiseValueContextControls,Boundary,CompilerProofChecks,CoreBoundary,Divergence,EmittedTail,Frame,LoopBoundary,LoopReframed*,LoopScope*,LoopSequence,MappedSequence,MappedTail,MemoryCallBoundary,MemoryCallControls,MemoryCallScopeControls,MemoryScopeAllocation,MemoryScopeBoundary,ReframedFailureDraftAxioms,ReframedFailureWitness,ReframedLoops,ReframedSequence,RelatedMemoryCapture,RelatedMemoryCaptureControls,RelatedStorageCapture,RelatedStorageCaptureControls,ReturnedStorageCapture,ReturnedStorageCaptureControls,RevertWitness,Sequence,SourceAddition*,SourceTerminalFailure,Stack,TailLoop,TailMachine,TripleSequence,TupleReturnConsumerControls,ValueReflection}` | Typed compiler transport and control proof components. |
| `Backend/InternalFlow/{RuntimeFrameScopedSource,RuntimeFrameV3EffectfulScalarSource,RuntimeFrameV3EffectfulSourceCheck,RuntimeFrameV3FrozenScopeFamily,RuntimeFrameV3RecursiveScopeCheck,RuntimeFrameV3RecursiveScopeLaws,RuntimeFrameV3ScalarParentRestore,RuntimeFrameV3ScalarRecursiveAgreement,RuntimeFrameV3ScalarRecursiveCall,RuntimeFrameV3ScalarRecursiveSource,RuntimeFrameV3ScalarSourceCheck,RuntimeFrameV3ScalarSourceCheckLaws,RuntimeFrameV3ScalarUnwind}` | Internal-flow call checkpoints; scope and retained obligations are stated in each module. |
| `Optimizer/{Controls,Laws,Pass,RoadmapComposition}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
