<!-- Generated from docs/module-map/roadmap.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# Roadmap statements

| Module | What it defines |
|---|---|
| `Roadmap/Contracts.lean` | Roadmap G01: the six final source-to-bytecode contracts, observations, resourced prefix families and compositional pass certificates as statements only (`Cert.comp`, `PublicCorrectness`); no final theorem is claimed ([roadmap-g01-interfaces.md](../feature-work/roadmap-g01-interfaces.md)). |
| `Roadmap/Frontend.lean` | Roadmap G05: checked frontend certificate interfaces as statements only: raw input, parse, resolution and metadata checkers (`Chain.checked`), digests as identity (`Digests.identity`, `Digests.only_invariant`), admitted settings: solc's two pipelines (three order/coder pairs) and the empty link map ([roadmap-g05-frontend.md](../feature-work/roadmap-g05-frontend.md)). |
| `Roadmap/Evm.lean` | Roadmap G06: the pinned Osaka EVM interface as statements only: the pin and its idealizations (`pinned`), the Osaka precompile table, the shared fixed functions with the per-run hash premise and `CREATE` addresses (`Fixed`), resources as gas schedules, fuel and source failure points (`GasRes`, `FailurePoints`), frame observation (`Halt.observe`) and the core/Bridge `Certificate` ([roadmap-g06-evm.md](../feature-work/roadmap-g06-evm.md)). |
| `Roadmap/TypedRun.lean` | `typedRunPrefixes`: the fuelled typed run (`Prog.runF`) read as a G01 prefix family, kept apart from `Roadmap/Contracts.lean` so that a source semantics importing the contracts does not reach the intrinsic run. |
| `Roadmap/Controls.lean` | Roadmap G07: inhabited and negative controls for the G01 contracts: a toy source, intrinsic layer, EVM and compiler meeting `PublicCorrectness` (`toy_publicCorrectness`), and refutations of an always-reverting, a byte-altering, a data-erasing and a malformed-source-accepting compiler; `PublicCorrectness.observes`, `PublicCorrectness.rejects`, `SourceSpec.not_nonVacuous_of_no_parse`. |
| `Roadmap/V16/SSCP2/NewAllocation.lean` | Actual dynamic-new data validity and MemOK preservation, with a closed local-length consumer. |
| `Roadmap/V16/SSCP2/NewAllocationControls.lean` | Live caller references, both pipelines, exact allocation-size/timeout/refusal phases and wrong-reference controls. |
| `Roadmap/V16/SourceTransactionConsumer.lean` | Bounded actual Source transaction pairs, exact states, rollback and Hoare consumer; no compiler/session closure |
| `Bridge/SolidityBridge/RoadmapV15/P10/PublishedBitwise.lean` | Bounded v15-evm-agreement checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/RoadmapV15/P10/PublishedBitwiseControls.lean` | Bounded v15-evm-agreement checkpoint; typed scope and retained obligations are stated in the module. |
| `Roadmap/V16/CreationReturnConsumer.lean` | Bounded v16-correctness-transfer checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/RoadmapV15/P10/PublishedRemainder.lean` | Bounded v15-evm-agreement checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/RoadmapV15/P10/PublishedRemainderControls.lean` | Bounded v15-evm-agreement checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/RoadmapV15/P10/InstructionSelectionAgreement.lean` | Bounded v15-evm-agreement checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/RoadmapV15/P10/InstructionSelectionControls.lean` | Bounded v15-evm-agreement checkpoint; typed scope and retained obligations are stated in the module. |
| `Lowering/P8/SourceSize.lean` | Bounded v16-correctness-transfer checkpoint; typed scope and retained obligations are stated in the module. |
| `Roadmap/V16/SourceSizeControls.lean` | Bounded v16-correctness-transfer checkpoint; typed scope and retained obligations are stated in the module. |
| `Roadmap/V16/NativeRevertConsumer.lean` | Bounded v16-correctness-transfer checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/RoadmapV15/P10/EqualityConsumer.lean` | G46.01 fetched EQ consumer of actual Scalar and pinned native definitions. |
| `Bridge/SolidityBridge/RoadmapV15/P10/EqualityControls.lean` | Populated exact native EQ states and typed equality clients. |
| `Examples/Roadmap/V16/FramedReasonConsumer.lean` | Literal source Error(string) specification consumer. |
| `Roadmap/V16/CreationLibrarySpec.lean` | Bounded v16-correctness-transfer checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/RoadmapV15/P10/InvocationEnvironment.lean` | Bounded v15-evm-agreement checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/RoadmapV15/P10/InvocationEnvironmentControls.lean` | Bounded v15-evm-agreement checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/RoadmapV15/P10/PublishedShifts.lean` | Bounded v15-evm-agreement checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/RoadmapV15/P10/PublishedShiftsControls.lean` | Bounded v15-evm-agreement checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/Backend/BytesFullMachine/FixedLayout.lean` | Default-local acceptance and intrinsic write at arbitrary frame base; refutes a universal word-bounded fixed `32*b` layout without asserting byte agreement. |
| `Backend/Passes/Bytes/FullMachine/Intrinsic.lean`, `Backend/Passes/Bytes/FullMachine/SourceIntrinsic.lean` | Intrinsic: Existing intrinsic compiler outcome projections: fault iff source divergence and zero pending skip on success; no byte-entry or byte-execution claim. SourceIntrinsic: H2944 lossless pairing of existing typed source and intrinsic results, with exact equality and unchanged conditional intrinsic compatibility; no byte-entry premise or full agreement claim. |
| `Examples/Backend/BytesFullMachine/Intrinsic.lean` | Negative intrinsic outcome controls: source divergence cannot have intrinsic success, and success cannot retain a positive pending skip. |
| `Backend/Passes/Bytes/FullMachine/Transport.lean` | Reversible scalar/environment word and byte-memory slice coordinates; exact success/refusal and sequential transport, with no full-machine endpoint claim. |
| `Backend/Passes/Bytes/FullMachine/TerminalTransport.lean` | Reversible coordinates for existing terminal step/run/checkedRun; preserves refusal, continuation, returned memory and complete payload observations, without claiming transaction rollback or full-machine agreement. |
| `Backend/Passes/Bytes/FullMachine/Storage.lean` | Numeric SLOAD/SSTORE stack adapter reusing WordStore/writeWord; exact read-back and whole-store frame preservation, without symbolic-slot realization or compiler agreement claims. |
| `Backend/Passes/Bytes/FullMachine/Control.lean` | Additive full-state coordinates and exact lift of v1 control/scalar steps, refusals, composition and instruction counts; no full-dispatch completion/fault policy or agreement interface freeze. |
| `Backend/Passes/Bytes/FullMachine/Memory.lean` | Exact full-state lift of existing memory/hash/environment steps and runs, preserving reached memory, refusal and sequential composition with byte-PC increments; no global dispatch or halt/fault policy. |
| `Backend/Passes/Bytes/FullMachine/Effect.lean` | Raw full-state component dispatch and actual byte fetch with exact v1 scalar/control and memory-step bridges; preserves terminal payloads but leaves global fault/completion, capacity and rollback policy unfrozen. |
| `Backend/Passes/Bytes/FullMachine/RawRun.lean` | Generic terminal-preserving finite trace composition and raw continuation prefixes; zero budget is continuation, not failure or termination, and checked divergence remains a separate obligation. |
| `Backend/Passes/Bytes/FullMachine/Checked.lean` | Checked supported effects, finite faults, STOP/end-PC completion and exact nonfault compatibility. |
| `Backend/Passes/Bytes/FullMachine/Trace.lean` | Exact infinite-trace/continuing-prefix equivalence, stable finite exits and exclusion of divergence after exit or coverage refusal. |
| `Backend/Passes/Bytes/FullMachine/Coverage.lean` | Exact checked refusal/fault boundaries and v1 control-step compatibility with explicit reached capacity. |
| `Backend/Passes/Bytes/FullMachine/V1Trace.lean` | Lifts every existing safe v1 byte trace, deriving support/fetch/capacity and retaining full non-control state. |
| `Backend/Passes/Bytes/FullMachine/Accepted.lean` | Bidirectional checked completion compatibility with unchanged scalar Stage.Accepted and its original entry premises; deterministic terminal uniqueness. |
| `Backend/Passes/Bytes/FullMachine/ScalarFailure.lean` | Exact raw scalar failure iff operand underflow, composed from existing arity-domain and short-stack proofs. |
| `Backend/Passes/Bytes/FullMachine/WordOverlap.lean` | Exact PUSH, modular subtraction and saturated shift word identities between existing scalar/environment coordinates. |
| `Backend/Passes/Bytes/FullMachine/Overlap.lean` | Exact scalar/memory evaluator overlap including refusal, with full-state crypto-family dispatch compatibility. |
| `Backend/Passes/Bytes/FullMachine/OperandFailure.lean` | Exact operand-underflow failure for scalar, memory/hash/environment, storage and terminal components using existing evaluators. |
| `Backend/Passes/Bytes/FullMachine/JumpFailure.lean` | Exact supported raw/checked fault causes, including taken-jump validity, untaken JUMPI bypass and pre/post capacity. |
| `Backend/Passes/Bytes/FullMachine/MemoryTrace.lean` | Exact fetched memory/hash/environment byte-run composition including refusal and complete state, deriving successful family coverage from the original run. |
| `Examples/Backend/BytesFullMachine/SourceErasure.lean` | Accepted require/assert equal-code controls and exact source-payload distinction; rules out an erased-code-only observer. |
| `Backend/Passes/Bytes/FullMachine/TerminalOverlap.lean` | Exact independent terminal-slice overlap and checked fetched step; support derived from actual successful execution. |
| `Backend/Passes/Bytes/FullMachine/TerminalTrace.lean` | Checked terminal-slice trace lift with exact executed-prefix cursor and unrestricted unreachable suffix. |
| `Backend/Passes/Bytes/FullMachine/TerminalEmission.lean` | Bidirectional full-state finite-exit agreement for original terminal emitters, retaining original local bounds and excluding divergence. |
| `Backend/Passes/Bytes/FullMachine/LoopTrace.lean` | Bidirectional positive-block characterization of actual full-state divergence, including state-changing iterations and finite entry prefixes. |
| `Examples/Backend/BytesFullMachine/StorageLoop.lean` | Fetched nine-instruction storage-increment backward loop: actual divergence, other-key frame and inhabited persistent-state change. |
| `Backend/Passes/Bytes/FullMachine/CheckedTrace.lean` | Exact mixed raw/checked continuing-step and positive-trace equivalence with every reached capacity boundary; no compiler-domain premise. |
| `Backend/Passes/Bytes/FullMachine/CheckedMemory.lean` | Bidirectional checked compatibility for original successful memory/hash/environment runs, deriving support and characterizing intermediate capacity locally. |
| `Backend/Passes/Bytes/FullMachine/CheckedDivergence.lean` | Bidirectional full-state raw/checked infinite-trace compatibility and exact reached-overflow obstruction under unbounded raw continuation. |
| `Backend/Passes/Bytes/FullMachine/RawFault.lean` | Actual finite checked fault iff reached overflow under unbounded raw continuation, composed through the existing iterator and diagnostic-state policy. |
| `Examples/Backend/BytesFullMachine/OverflowLoop.lean` | Actual stack-growing backward byte loop: unbounded raw continuation but finite checked overflow fault, with a closed empty-stack witness and full memory/store/frame preservation. |
| `Backend/Passes/Bytes/FullMachine/Producer.lean` | Approved static typed producer signature and exact artifact encoding; concrete production and correctness remain obligations. |
| `Backend/Passes/Bytes/FullMachine/Observation.lean`, `Backend/Passes/Bytes/FullMachine/ObservationTotal.lean`, `Backend/Passes/Bytes/FullMachine/ObservationPrefix.lean` | Observation: Approved independent full-state finite/divergent/refused observations, uniqueness and unchanged v1 accepted-stage compatibility. ObservationTotal: Classical exhaustiveness and unique existence of the approved byte observations for every byte program and full initial state. ObservationPrefix: Preservation and reflection of every approved full-state observation through actual continuing prefixes, reusing trace composition, totality and uniqueness. |
| `Backend/Passes/Bytes/FullMachine/Artifact.lean` | Actual total assembly of literal opcode programs, exact code/link references and bidirectional preservation of every independent full-state observation. |
| `Backend/Passes/Bytes/FullMachine/PacketTrace.lean` | Full-state checked lifting of existing fetched conditional jump packets, deriving trace support and retaining untaken-target freedom. |
| `Backend/Passes/Bytes/FullMachine/ConditionalEmission.lean` | Actual false-branch terminal composition and bidirectional complete observation agreement via existing packet and emitter semantics. |
| `Backend/Passes/Bytes/FullMachine/CheckFragment.lean` | Static require/assert-tagged literal artifact with internally proved payload fit, nonwrapping target and actual destination validity. |
| `Backend/Passes/Bytes/FullMachine/CheckFragmentTrace.lean` | Actual checked execution and all-observation agreement for both static check-fragment arms, including exact false payload and full reached state. |
| `Backend/Passes/Bytes/FullMachine/CheckFragmentSource.lean` | Original typed require/assert failure payload association with the static artifact, retaining full byte-state observations and explicit local condition-evaluation boundary. |
| `Backend/Passes/Bytes/FullMachine/CheckSuccess.lean` | Original true-check source success and actual four-step full-state byte completion, with all-observation equivalence and explicit condition-lowering boundary. |
| `Backend/Passes/Bytes/FullMachine/SymbolicCheck.lean` | Actual symbolic check assembly with internally bounded literal-condition layout, exact emitted code and scanner-valid relocated target. |
| `Backend/Passes/Bytes/FullMachine/SymbolicCheckTrace.lean` | Checked execution of relocated conditional packets and exact full-state false-arm observations. |
| `Backend/Passes/Bytes/FullMachine/SymbolicCheckLiteral.lean` | Actual literal condition transport into relocated checks, original source outcomes and full-state byte success/failure observations. |
| `Backend/Passes/Bytes/FullMachine/AssembledScalar.lean` | Full-state execution and bidirectional observation transport for existing placed scalar assembly traces. |
| `Backend/Passes/Bytes/FullMachine/ScalarCheck.lean` | Scalar-prefix symbolic check construction using existing layout proofs, with exact literal-artifact compatibility. |
| `Backend/Passes/Bytes/FullMachine/ScalarCheckTrace.lean` | General scalar-prefix and relocated-packet composition with exact full-state terminal observations from PC zero. |
| `Backend/Passes/Bytes/FullMachine/NegatedCheck.lean` | Concrete nonliteral negatedTrue source/byte failure agreement with internally discharged assembly and stack bounds. |
| `Backend/Passes/Bytes/FullMachine/WordImage.lean`, `Backend/Passes/Bytes/FullMachine/WordRead.lean`, `Backend/Passes/Bytes/FullMachine/WordWrite.lean`, `Backend/Passes/Bytes/FullMachine/WordSequence.lean`, `Backend/Passes/Bytes/FullMachine/WordSequenceImage.lean`, `Backend/Passes/Bytes/FullMachine/WordSequenceLossless.lean` | WordImage: Full-width byte-image readback, disjoint-write framing and fetched checked execution with bidirectional observations; no global layout premise. WordRead: Static full-width read sequences in byte/assembled contexts, exact source environment value transport and bidirectional observations. WordWrite: Checked static-address stores establish full-word images and compose with readback, preserving and reflecting every observation. WordSequence: Static-address store sequences consume runtime words with exact ordered memory, byte offsets and all-observation composition. WordSequenceImage: Ordered-write images and actual readback with later-write separation, preserving every subsequent observation. WordSequenceLossless: Disjoint ordered images determine all runtime words, allowing different initial memories; exact image equivalence over a shared base. |
| `Backend/Passes/Bytes/FullMachine/EnvironmentInput.lean`, `Backend/Passes/Bytes/FullMachine/EnvironmentTransfer.lean`, `Backend/Passes/Bytes/FullMachine/EnvironmentPacket.lean`, `Backend/Passes/Bytes/FullMachine/EnvironmentInitialize.lean`, `Backend/Passes/Bytes/FullMachine/EnvironmentImageLossless.lean` | Original compiler-input simulation and full-width environment words; actual byte read/initialization observation bridges with explicit local boundaries. EnvironmentPacket: Composed intrinsic environment reads yield uniquely determined full-width scalar packets from original Input, preserving arbitrary stack suffixes. EnvironmentInitialize: Actual intrinsic packets determine checked initialization and source-key readback with full observation equivalence; byte-entry operands remain explicit. EnvironmentImageLossless: Complete five-key packets and disjoint memory images retain exactly all original environment values, without equating entire states or selecting entry. |
| `Dedup/Preserved.lean` | Proves the approved twelve checked-arithmetic source statement specializations at their existing complete types. |
| `DocLint/Model.lean` | Arithmetic over measured prose-checker rows. |
| `DocLint/Corpus.lean` | Checker-derived corpus and effective policy snapshot. |
| `DocLint/Clean.lean` | Proof of the documentation lint goal over the checked corpus. |
| `Goals/ElabTotal.lean` | The elaborator-kernel totalization goal `elabKernelTotal` (et3-elab-knot-total), open: the knot of `Syntax/Elab/Stmt.lean` satisfies its defining equations (`ElabKernelFix`, `ElabKernelNames`), admits induction over its successful runs (`ElabKernelInduction`), and the helpers it reaches keep theirs (`ElabKernelHelpers`). |
| `Examples/Goals/ElabTotal.lean` | Pinned `#roadmap_goal` open check for `elabKernelTotal`, with failing-knot controls. |
| `Goals/FrontendValidation.lean` | `frontendValidatorsExercised`: external solc execution assumptions and compositional structural acceptance guarantees; frozen inventory of 269 resolving validator names. |
| `Examples/Goals/FrontendValidation.lean` | Pinned open roadmap status for `frontendValidatorsExercised` and validator inventory length 269. |
| `Interfaces/FrontendExecution.lean` | External exact compiler artifact, successful invocation, faithful JSON and selected IR boundary; no compiler semantic correctness assumption. [Execution caveats](../audits/frontend-interfaces.md#execution-evidence). |
| `Interfaces/FrontendValidation.lean` | Fixed structural contracts for reader refusals and identities, JSON/arithmetic, call attachment, Yul static/safety/reference checks, and IR/data admission. [Validation caveats](../audits/frontend-interfaces.md#structural-validation). |
| `Goals/{Headline,Endpoint,Loops,Hash,Panic,Taclets,Total}.lean` | One finish-line component goal per module, each owned by the lane that states or proves it. |
| `Goals/Plan.lean`, `Goals/Finish.lean` | The plan goals outside the finish line, and `projectFinished`, the conjunction of the seven components. |
| `Examples/Goals/*` | One pinned `#roadmap_goal` status check per goal module; `Finish.lean` checks the finish line's structure instead of its shrinking `blocked by` list. |
| `Finish/Assembly.lean` | `project_finished_of_open`: `projectFinished` from the two open components (`lowerLoopsCorrect`, `runCarriesPanicCodes`) and the five proved ones; not the finish claim (H798). |
| `Examples/Finish/Assembly.lean` | Axiom pin of `project_finished_of_open`; audit of the finish contract: `compilerTotal` on `ProgOk []`, the endpoint's refusals and world premises, the `Evm.run` boundary. |
| `Roadmap/G49Final/PassCorrect.lean` | H64 pass template: one `Behaviour` type, one constructive refinement `PassCorrect` (explicit `need`, forward A/F/G and backward A/G transport, environment soundness/surjectivity), `PassCorrect.trans`, the intrinsic `PassList`, its `fold` and `public_end_to_end` ([h55-g49-final-theorem.md](../feature-work/h55-g49-final-theorem.md)). |
| `Roadmap/G49Final/PassCorrectAdapters.lean` | `Behaviour.ofLang`; the one full-`Cert` adapter (`cert_adapter`) and its Lowering/Compilation/Execution/P8b carriers; the single source-end boundary (`source_from_admitted`, `source_ready`) and `PassCorrect.refines`. |
| `Roadmap/G49Final/FoldedPublic.lean` | `g49_g50_of_fold`: the conditional G49/G50 statement as a fold over the three frozen G01 passes (`pipeline`, `FoldStatement`), with the frozen `PublicCorrectness`/`SpecTransfer`; fifteen residual obligations stay explicit `PublicObligations` fields. |
| `Roadmap/G49Final/BridgeGoal.lean` | H68 owner-bridge target type `BridgeGoal` (the existing `PassCorrect` with prescribed map, bound and the entire original local conclusion), its projections and the full-`Cert` positive control `cert_bridge`; no bridge is assumed. |
| `Roadmap/G49Final/PassChain.lean` | Frozen G01 certificate-chain backfill: composes the existing Lowering, Compilation and Execution certificates at the lowered world and assembled artifact; constructs no producer. |
| `Goals/IntrinsicSession.lean` | The intrinsic-session plan goal `intrinsicSessionSemantics` (`is0-intrinsic-session`) with its `IntrinsicSession` law vocabulary, moved out of `Goals/Plan.lean` (H666). |
| `Examples/Goals/IntrinsicSession.lean` | The pinned `#roadmap_goal` check and negative controls for `intrinsicSessionSemantics`. |
| `Goals/LoweringDiagram.lean` | The `Shrink.Lowering` simulation-diagram vocabulary (`Diagram`, `CallerBound`, `productionNames`, …) that `loweringBySimulation` is stated over; no goal. |
| `Goals/LoweringSim.lean` | `loweringBySimulation`: the H517 lowering shrink goal, open (one simulation diagram over the actual production lowering on t0's fragment; session lift deferred by H556). |
| `Examples/Goals/{LoweringSim,YulLayoutView,YulLayoutPilot}.lean` | One pinned `#roadmap_goal` open check per shrink goal; `Examples/Goals/Shrink.lean` imports the three. |
| `Goals/TrustedSurfaceClosed.lean` | The plan goal `trustedSurfaceClosed` (`va1-trust-surface`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/DifferentialAgreement.lean` | The plan goal `differentialAgreement` (`va3-semantic-validation`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/BenchmarkBudgetsMet.lean` | The plan goal `benchmarkBudgetsMet` (`vu1-benchmarks`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/FastModeAgrees.lean` | The plan goal `fastModeAgrees` (`vu2-fast-mode`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/CertificateCheckSound.lean` | The plan goal `certificateCheckSound` (`vu3-certificates`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/CallSummarySound.lean` | The plan goal `callSummarySound` (`vu4-modular`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/GenericYulViewsPreserve.lean` | The plan goal `genericYulViewsPreserve` (`t1-yul-views-generic`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/OffCriticalPath.lean` | The plan goal `controlsOffCriticalPath` (`t2-controls-off-path`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/DedupStatementsPreserved.lean` | The plan goal `dedupStatementsPreserved` (`t3-dedup-rollout`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/DocLintClean.lean` | The plan goal `docLintClean` (`g2-doc-lint`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/DocHistoryPurged.lean` | The plan goal `docHistoryPurged` (`g3-history-purge-docs`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/CommentsAsCode.lean` | The plan goal `commentsAsCode` (`g4-comments-to-code`), moved out of `Goals/Plan.lean` (H666). |
| `Goals/OpcodeEvalUniversal.lean` | The plan goal `opcodeEvalUniversal` (`v1-yul-checks-universal`) with its `OpcodeSpec` vocabulary and the three family obligations, moved out of `Goals/Plan.lean` (H666). |
| `Goals/LeanInventorySound.lean` | The plan goal `leanInventorySound` (`k1-lean-inventory`) with its `Inventory` vocabulary, moved out of `Goals/Plan.lean` (H666). |
| `Goals/YulAcceptedCompilesWithArtifact.lean` | The plan goal `yulAcceptedCompilesWithArtifact` (`y1-yul-artifact-producers`) with its `YulArtifact` accepted language, moved out of `Goals/Plan.lean` (H666). |
| `Goals/ProseRatioRuleSound.lean` | The plan goal `proseRatioRuleSound` (`pb2-prose-ratio-rule`) with its `ProseRatio` vocabulary, moved out of `Goals/Plan.lean` (H666). |
| `Goals/GoalPinSpecBase.lean` | The goal-pin vocabulary `GoalPinSpec` opened by `Goals/GoalPinsSpec.lean`, moved out of `Goals/Plan.lean` (H666). |
| `Examples/Goals/TrustedSurfaceClosed.lean` | The pinned `#roadmap_goal` check for `trustedSurfaceClosed`. |
| `Examples/Goals/DifferentialAgreement.lean` | The pinned `#roadmap_goal` check for `differentialAgreement`. |
| `Examples/Goals/BenchmarkBudgetsMet.lean` | The pinned `#roadmap_goal` check for `benchmarkBudgetsMet`. |
| `Examples/Goals/FastModeAgrees.lean` | The pinned `#roadmap_goal` check for `fastModeAgrees`. |
| `Examples/Goals/CertificateCheckSound.lean` | The pinned `#roadmap_goal` check for `certificateCheckSound`. |
| `Examples/Goals/CallSummarySound.lean` | The pinned `#roadmap_goal` check for `callSummarySound`. |
| `Examples/Goals/GenericYulViewsPreserve.lean` | The pinned `#roadmap_goal` check for `genericYulViewsPreserve`. |
| `Examples/Goals/OffCriticalPath.lean` | The pinned `#roadmap_goal` check for `controlsOffCriticalPath`. |
| `Examples/Goals/DedupStatementsPreserved.lean` | The pinned `#roadmap_goal` check for `dedupStatementsPreserved`. |
| `Examples/Goals/DocLintClean.lean` | The pinned `#roadmap_goal` check for `docLintClean`. |
| `Examples/Goals/DocHistoryPurged.lean` | The pinned `#roadmap_goal` check for `docHistoryPurged`. |
| `Examples/Goals/CommentsAsCode.lean` | The pinned `#roadmap_goal` check for `commentsAsCode`. |
| `Examples/Goals/LeanInventorySound.lean` | The pinned `#roadmap_goal` check for `leanInventorySound`. |
| `Examples/Goals/YulAcceptedCompilesWithArtifact.lean` | The pinned `#roadmap_goal` check for `yulAcceptedCompilesWithArtifact` and its `YulArtifact` controls. |
| `Examples/Goals/ProseRatioRuleSound.lean` | The pinned `#roadmap_goal` check for `proseRatioRuleSound` and its `ProseRatio` controls. |
| `Goals.lean`, `Tools/Goal.lean`, `Examples/Goals.lean` | Roadmap `@[goal]` definitions, the attribute and `#roadmap`, and pinned output, respectively. |
| `Goals/IntrinsicStorage.lean` | The storage/preimage strengthening `intrinsicStorageAccounting` (`is0-intrinsic-session`) of the intrinsic-session goal: `IntrinsicSession.Laws` plus `StorageLaws` (concrete `View.stored`, `FrameInputs`, `call_inputs`, `create_inputs` over `IntrinsicStorage.Preimages`). |
| `Examples/Goals/IntrinsicStorage.lean` | The pinned open `#roadmap_goal` check for `intrinsicStorageAccounting`, with storage layout and preimage controls. |
| `Goals/Shrink.lean` | The two H517 shrink goals, open: `yulLayoutView` (one view recursive over `Shrink.Layout`, with laws, pinned geometry and per-shape instances) and `loweringBySimulation` (one simulation diagram over the actual production lowering on t0's fragment; its `Lowering`/`PassCorrect` lift is added after the intrinsic session semantics, H556). |
| `Examples/Goals/Shrink.lean` | Pinned `#roadmap_goal` open checks for both shrink goals. |
| `Goals/LoweringSession.lean` | `Shrink.Lowering.SessionLift`, the session-level conjunct of `loweringBySimulation` (H556 A): the raw compilation and `loweredWorld`, the program-to-body binding `Bound`, `envAbs`, a `PassCorrect` into `IntrinsicSession.spec F` with resource transport `D.fuel`, and boundary storage/event agreement through `globRel` (`Agrees`); no goal. |
| `Goals/PanicRun.lean` | `panicRunOutcomes`, proved in the module by `Correctness.Panic.run_outcomes` from the existing runner lemmas: the outcome contract of the panic-carrying runner `Panic.Run.program` / `Run.stmt` (sequencing, blocks, loops, internal calls, self-catch, assertion, revert and catch data, the local V1 projections); a component of `runCarriesPanicCodes`. |
| `Goals/PanicProvenance.lean` | `panicCodeProvenance`, open: every intrinsic halt of `Panic.Run.program` / `Run.stmt` carries `siteCode origin.site`; a component of `runCarriesPanicCodes`. |
| `Yul/Layout/Shared/Vocabulary.lean` | Shared `Solidity.Goals.Shrink` region, layout, location, physical state, tree, cell, parameter and geometry types; physical accessors, object footprint and slot placement. Independent of the per-shape instance relation in `Goals/Shrink.lean`. |
| `Yul/Layout/Shared/Recursive.lean` | Unchanged `Solidity.Goals.Shrink` recursive layout readers, writers, footprints, separation, fitting predicates, layout view and general laws. |
| `Yul/Layout/Shared/Contracts.lean` | Unchanged `Solidity.Goals.Shrink` memory-shape layout, slot-region predicate, geometry and scalar-pilot contracts; reexports the shared recursive interface without importing the per-shape instance relation. |
