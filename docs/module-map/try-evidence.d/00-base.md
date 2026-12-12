# External try execution evidence
| Module | What it defines |
|---|---|
| `Semantics/ExternalTryWitness.lean` | Exact external oracle/decoder equations and normal-return witnesses for all four try alternatives; caller-failure controls. |
| `Counterexamples/DiamondTry.lean` | A reached try admits a caller revert, refuting its universal callback diamond under either payment flag. |
| `Examples/Tactics/{CreationTrySource,CreationTrySourceIR,Entry*,ExternalTry*,Library*,PaymentSource,TryConditions,TryPanicCarrier}` | Try-call, creation-try, entry-return and payment examples: explicit-oracle controls, success and catch formulas, payloads and refusals. |
| `Calculus/Sound/ExternalTryWitness.lean` | State-indexed deterministic diamond transport from explicit normal try and allocated catch-data witnesses; no validity or callback promotion. |
| `Semantics/TryConditions.lean` | Exact full-result self/oracle and payload-catch conditions, with argument-prefix success/failure transport. |
| `Semantics/TryCreateConditions.lean` | Exact creation-try conditions over the unchanged typed world interface. |
| `Calculus/Sound/TryConditions.lean` | Guarded ordinary formula transport for all results/frames and exact normal-or-exhausted diamond account. |
| `Semantics/EntryReturn.lean` | Conditional source/serializer call composition, exact heap/reference/caller capture, failures and bounded-to-ordinary execution agreement. |
| `Tools/EntryReturn.lean` | Exact-declaration, original-prefix-scope entry-only serializer for a primitive prefix plus one source-marked bytes/string memory result, or one return-only external-void function value. |
| `Semantics/CreationTryFrame.lean` | Typed pending caller/creation/handler/tail composition over existing World operations, exact failure and allocation laws, universal bounded-to-ordinary approximation. |
| `Frontend/CreationTryImport.lean` | Complete-declaration, identity-resolved stateless unpaid creation-try source compiler with actual constructor, local argument, returned handle and Error payload branches. |
| `Tools/CreationTryReplay.lean` | Bounded native creation source observations with explicit checked runtime context, actual typed world threading and refusal controls. |
| `Semantics/LibraryTryFrame.lean` | Installed library try boundary with total raw extraction, outer decoder, exact caller resume/context/storage/ledger laws and ordinary transport. |
| `Frontend/LibraryTryImport.lean` | Complete checked library/caller declarations and exact scalar/storage-formal mapping into caller-typed programs. |
| `Tools/LibraryTryReplay.lean` | Explicit concrete linked runtime context, canonical Boolean input, once-only world execution and caller-storage observations. |

M1 producer witnesses: `Evm/TryByteImage.lean` bounds scalar-frame byte images and overlap/snapshots; `Evm/TryByteCapture.lean` reuses typed allocation/raw halt; `Evm/TryPanicProducer.lean` computes the source-linked 36-byte component.
`Examples/Tactics/TryPanicProducer.lean` separates constructed-call controls. The [bounded milestone](../feature-work/diamond-try-m1.md) neither admits physical assembly nor proves target-byte/original-callee transport.

| Module | Purpose |
|---|---|
| `Evm/TryPanic*` | Bounded try/panic source model and constructed-call carriers. See [diamond-try-h8-source-model](../feature-work/diamond-try-h8-source-model.md). |
| `Frontend/SolcJson/TryPanicSourceData.lean`, `Frontend/SolcJson/TryPanicSourcePlan.lean`, `Frontend/SolcJson/TryPanicSourceCaller.lean`, `Examples/Tactics/TryPanicSource{Plan,Determinism,Whole}.lean` | Quoted pinned AST/input and structural derivations; controls. |
| `Semantics/ContractWorldCertificates.lean` | Published paid-run/source-wrapper operation certificates, reused unchanged from origin/master cc155f36. |
| `Semantics/PaymentWorld.lean` | Typed stipend source frames over actual world calls; send completed-failure handling, transfer exact halt transport, no-op/funding and atomic rollback laws. |
| `Frontend/PaymentPlan.lean` | Complete declaration-resolved creation/send and initializer/receive/transfer/getter source shapes; unknown effects and full-gas calls refused. |
| `Frontend/PaymentImport.lean` | Imports actual receive/getter code, builds typed initializer handle assignment and paid creation/payment compositions with source identities. |
| `Tools/PaymentReplay.lean` | Ordered deterministic source-world observations with actual nested bytes and committed-world audits; gas remains an independent obligation. |
| `Backend/Creation/*` | Creation artifacts: sections, CODECOPY/RETURN wrapper, PUSH widths, layout and controls. |
| `Backend/Failure/*` | Failure encoding: PUSH32 immediates, panic boundaries and controls. |
| `Evm/{MemoryCopyBound,MemoryFixedCompile,MemoryFixedCopyExamples,MemoryFixedMixedCopy,MemoryFixedMixedExamples,MemoryFixedShape*,MemoryFixedStorageCopy,MemoryStorageConstructionCompile,MemoryStorageCopyCode,MemoryStorageCopyExamples,MemoryStorageCopyLaws,MemoryStorageCopyLoop,MemoryStorageCopySource,MemoryStorageLifecycleExamples,MemoryStorageObjectCopy,MemoryStorageStructCopy}` | Memory-to-storage and fixed-array copy loops, laws, compile certificates and examples. |
| `Storage/Representation/*` | Storage representation of scalar, struct, mapping and array values, with witnesses and pins. See [feature document](../feature-work/storage-value-representation.md). |
