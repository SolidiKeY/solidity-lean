# Read-only calls and world-call consumers

| Module | Purpose |
|---|---|
| `Backend/Passes/SourceTypedCall.lean` | Typed factorisation of the resolved source external call into capture (`CapturedAt`), encoding/code check and resume. |
| `Backend/Passes/SourceCallBoundary.lean` | Source call-boundary equations: horizon/depth/static-value refusal, static journal refusal, declared-return revert/short failures. |
| `Backend/Passes/SourceCallFrame.lean` | Child `dispatch` success/revert/halt transport through `enterInstance`; live mark. |
| `Backend/Passes/SourceCallControls.lean` | Unknown nonself, reentry, rollback, return-shape and argument-checkpoint source call controls. |
| `Lowering/Readonly/{ArgumentControls,Call*,Capture*,CollectionEffects,Controls,CopyControls,DeleteControls,DeleteEffects,EffectRules,Environment*,EvalEffectsBase,FullCaptureControls,HelperControls,HistoryRollback,HistoryRollbackControls,InvocationFrame,JournalLeaves,KeyStepEffects,LibraryFrameEffects,LoadEffects,LocalInitializationControls,LocalInitializationEffects,LocationControls,LocationEffects,LoweringControls,MachineEffectControls,MachineEffects,Primitive*,ReadEffects,ReadStatement,ReceiverCapture,ReceiverControls,ReferenceEffects,ResumeControls,RootControls,SourceAggregateReadEffects,SourceAllHistories,SourceBodyControls,SourceBodyEffects,SourceBuiltinEffects,SourceCall*,SourceDispatchControls,SourceDispatchEffects,SourceEnvironmentControls,SourceEnvironmentEffects,SourceHistory,SourceHistoryBase,SourceKnown*,SourceLoopControls,SourceLoopEffects,SourceLvalueCallControls,SourceLvalueCallEffects,SourcePayload*,SourceReadBuiltinControls,SourceSequenceControls,SourceSequenceEffects,SourceStatementControls,SourceTryEffects,StaticJournal,StoreEffects,TupleCopyEffects,ZeroControls,ZeroEffects}` | Read-only external calls: capture, raw call, return transport and failure equations. |
| `Lowering/V08/SourceCallPhase.lean` | Same-invocation raw `callAddr` phase before caller decoding; `extCall` phase equation. |
| `Lowering/V08/SourceCallPhaseControls.lean`, `Lowering/V08/SourceExternalPhaseControls.lean` | Answer-driven unknown-call raw phase and typed external expression controls (signed word, short, revert, no code). |
| `Lowering/V08/SourceClockTransactions.lean` | Actual Source.runTx and typed-world request-clock execution with raw/end/reset observations; handwritten RBody/entry, not canonical compilation. |
| `Backend/WorldCalls/*` | Conditional compiler world-call interfaces and their callback, external and self-call consumers. See `Backend/InternalFlow/RuntimeFrameInterfaceV3.lean`. |
| `Lowering/Readonly/SourceExpressionParts/*.lean`, `Lowering/Readonly/SourceExpressionEffects.lean` | Generated exact constructor cuts and exhaustive actual expression successor history; full evaluator induction remains separate. |
| `Lowering/Readonly/SourceStatementParts/*.lean`, `Lowering/Readonly/SourceStatementEffects.lean` | Generated21 intrinsically typed actual statement cuts and exhaustive successor journal effect; smaller-bound At retained. |
| `Semantics/CallResume.lean` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
