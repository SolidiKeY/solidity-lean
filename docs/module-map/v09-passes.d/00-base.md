# V09 compiler-pass components

| Modules | Purpose |
|---|---|
| `Backend/Passes/{AssignmentSubtraction*,CaptureCases,CapturedReadback,CapturedValueStability,ConditionalReferenceInput,DivergenceWitness,EntryReception,FaultReached,FaultTail,HeapBoundary,HeapPrefix,LoopAllocatingSuffix,LoopCallsBoundary,MemoryCompilerSequence,QueueCompletionControls,QueueCompletionPins,ReferenceCall*,ReindexedMemory,RuntimeCaptureReflection,RuntimeReturnCapture,SharedPair,ShortCircuitBoundary,ShortCircuitWitness,SignedWidthGuard,Spin,StatefulValues,TailDivergence,TerminalReflection,TripleFailures,TripleSuffix,ValueCertificate,ValueSequence,WidthApplication}` | Value and reference capture passes, readback, failures and divergence witnesses. See [V09](../feature-work/roadmap-v09-compiler-passes.md). |
| Other `Backend/Passes/*Controls.lean` and `*Pins.lean` | Controls on the `CompileExamples` fixture; axiom guards. |
