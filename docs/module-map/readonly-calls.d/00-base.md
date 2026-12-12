# Read-only calls and world-call consumers

| Module | Purpose |
|---|---|
| `Backend/Passes/SourceTypedCall.lean` | Typed factorisation of the resolved source external call into capture (`CapturedAt`), encoding/code check and resume ([g22-readonly-calls](../feature-work/g22-readonly-calls.md)). |
| `Backend/Passes/SourceCallBoundary.lean` | Source call-boundary equations: horizon/depth/static-value refusal, static journal refusal, declared-return revert/short failures ([g22-readonly-calls](../feature-work/g22-readonly-calls.md)). |
| `Backend/Passes/SourceCallFrame.lean` | Child `dispatch` success/revert/halt transport through `enterInstance`; live mark ([g22-readonly-calls](../feature-work/g22-readonly-calls.md)). |
| `Backend/Passes/SourceCallControls.lean` | Unknown nonself, reentry, rollback, return-shape and argument-checkpoint source call controls ([g22-readonly-calls](../feature-work/g22-readonly-calls.md)). |
| `Lowering/Readonly/*` | Read-only external calls: capture, raw call, return transport and failure equations. See [g22-readonly-calls](../feature-work/g22-readonly-calls.md). |
| `Lowering/V08/SourceCallPhase.lean` | Same-invocation raw `callAddr` phase before caller decoding; `extCall` phase equation ([g22-readonly-calls](../feature-work/g22-readonly-calls.md)). |
| `Lowering/V08/SourceCallPhaseControls.lean`, `Lowering/V08/SourceExternalPhaseControls.lean` | Answer-driven unknown-call raw phase and typed external expression controls (signed word, short, revert, no code) ([g22-readonly-calls](../feature-work/g22-readonly-calls.md)). |
| `Lowering/V08/SourceClockTransactions.lean` | Actual Source.runTx and typed-world request-clock execution with raw/end/reset observations; handwritten RBody/entry, not canonical compilation. |
| `Backend/WorldCalls/*` | Conditional compiler world-call interfaces and their callback, external and self-call consumers. See [g42-world-call-consumers](../feature-work/g42-world-call-consumers.md). |
| `Lowering/Readonly/SourceExpressionParts/*.lean`, `Lowering/Readonly/SourceExpressionEffects.lean` | Generated exact constructor cuts and exhaustive actual expression successor history; full evaluator induction remains separate. |
| `Lowering/Readonly/SourceStatementParts/*.lean`, `Lowering/Readonly/SourceStatementEffects.lean` | Generated21 intrinsically typed actual statement cuts and exhaustive successor journal effect; smaller-bound At retained. |
| `Semantics/CallResume.lean` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
