# V08 independent adapters
| Module | Purpose |
|---|---|
| `Lowering/V08/{AbiControls,AbiObservations,Audit,BoolErrorControls,BoolErrorLowering,Callable,CallableMetadata,CallableReflection,CallbackControls,ConditionalCallable,ConstructorContinuations,ConstructorScalarTransport,Controls,CreationPremises,CreationSuccessControls,CryptoControls,CryptoObservations,DeclarationRoles,EmitControls,EnvironmentProjection,H1Audit,HandlerControls,InheritedControls,InheritedMetadata,IntegerCallable,Library*,LocalCallableTransport,MetadataControls,NestedControls,PayableControls,PayableMetadata,PrefixControls,ProjectionControls,PureArgumentCallable,RoleControls,ScalarCallableTransport,SelectorControls,SelectorObservations,SliceFailureControls,SliceFailureLowering,SourceConstructorArgumentsControls,SourceDeploymentControls,SourceDeploymentSessionControls,SourceFailedDeploymentControls,SourcePayableDeploymentControls,SourceSessionControls,SourceSessionCreditControls,SourceTransactionControls,TransactionPrefixes,Transactions,TupleCallable,UnsignedUpdateCallable,UnsignedUpdateCallableControls,WordCastCallable,WorldCatalogue,WorldCatalogueTransport,WorldContextComposition,WorldImage,WorldImageAccess,WorldReset,WorldResetControls}` | World-lowering adapters: callables, ABI and selector observations, metadata, transactions, creation and library frames, with their controls. See [V08](../feature-work/roadmap-v08-world-lowering.md). |
| `Lowering/V08/LiteralFailure*` | Literal-failure lowerings: revert reasons, return slots, tuple aborts, encodings and copies, each with its controls. See [g21-failure-lowering](../feature-work/g21-failure-lowering.md). |
| `Lowering/V08/Source*` | Source-side world lowering for environment, failures, keccak, emit, callables, dispatch, custom errors, ABI and rethrow, each with controls. |
| `Lowering/V08/SourceTransient*` | Source transient-storage runs: reentry, owner rollback and commit, payments and rethrow, with controls. |
| `Calculus/CallFunctionAffine.lean` | VA2 checked call-family consumer (AU04): checked affine power coefficients, early-overflow preservation and exact shared-leaf cases |
| `Tools/CallFunctionShare.lean` | Stable explicit API aliases and original-walk versus whole-leaf measurements |
| `Examples/Tactics/CallFunctionAffine.lean` | Inhabited order, zero, word-edge, overflow and false-result controls |
| `Examples/Tactics/CallFunctionShare.lean` | Actual parsed non-offset call-family source proofs and old/new leaf pins |
| `Examples/Tactics/CallFunctionShareControls.lean` | Parsed countermodels and transactional profile/no-shrink refusal controls |
| `Calculus/CloseCallSharing.lean` | Bounded default leaf consumer; synchronous internal profile certificates and disjoint plain/joined routes |
| `Examples/Tactics/CallSharingDefault.lean` | Closer-only import, default source proofs, named leaf and joined-call controls |
| `Bridge/SolidityBridge/RoadmapV15/P10/{ArithmeticShiftConsumer,BalanceEnvironmentConsumer,BalanceWarmTransport,BinaryGuards,BitwiseConsumer,BitwiseFixtures,BitwiseWords,BlockMetadata,BooleanNotConsumer,BooleanNotFixtures,BooleanNotWords,ByteObservation,CalldataExtent,CodeExtent,CountedAppend,DecoderAgreement,EnvironmentGuards,EnvironmentObservationProducer,EnvironmentObservationWitness,EnvironmentSelection,EnvironmentTasksV1,EqualityConsumer,Execution,ExponentConsumer,ExternalCodeExtent,FrozenInterface,FrozenWitness,HeaderEnvironment,IndexedRefusalInterfaceV1,InequalityConsumer,InstructionSelectionAgreement,InstructionSelectionRefusal,InstructionSelectionSequence,InstructionSelectionStop,Interface,InvocationEnvironment,JumpMemberConsumer,JumpZeroConsumer,LogicalShiftConsumer,LogicalShiftExecution,LogicalShiftFixtures,LogicalShiftLayout,LogicalShiftWords,MachineObservation,MetadataPushConsumer,Modular,NegationBody,NegationSourceConsumer,NegationTest,NonbranchTables,PopConsumer,PushDecoderAgreement,PushFamily,ReturnCopyBounds,ReturnSizeObservation,SelfBalanceTransport,SignExtensionAllWitness,SignExtensionConsumer,SignExtensionPositive,SignExtensionPositiveWitness,SignExtensionResidueWitness,SignedCleanupAlignment,SignedCleanupComposition,SignedCleanupFixtures,SignedCleanupSites,SignedCleanupTail,SignedCompositionFixtures,SignedDivisionConsumer,SignedGeConsumer,SignedLeExecution,SignedLeFixtures,SignedLeLayout,SignedLePrimitive,SignedLeWord,SourceWordBytes,StackFamilyConsumer,StorageChaseCost,StorageChaseExecution,StorageChaseFixtures,StorageChaseLayout,StorageOwnerFixtures,StorageReadConsumer,StorageWarmTransport,UintNotConsumer,UintNotFixtures,UintNotWords,UnsignedCleanupExecution,UnsignedCleanupFixtures,UnsignedCleanupLayout,UnsignedDivisionConsumer,UnsignedNonStrictConsumer,UnsignedOrderConsumer,WordPushConsumer,WordPushFixtures,WrappingArithmeticConsumer,WrappingArithmeticFixtures,WrappingArithmeticWords}` | Fetched-opcode agreement: each Backend instruction decoded, charged and executed on the reference EVM State with explicit gas and stack bounds, plus the frozen interface. |
| `Bridge/SolidityBridge/RoadmapV15/P10/*Controls` | Populated whole-State witnesses and gas, fuel, stack and order refusals for the fetched-opcode agreement proofs. |
| `Bridge/SolidityBridge/RoadmapV15/WordByteTransport.lean` | Reused pure backend immediate/word/byte transport; unchanged original owned proof package. |
| `Bridge/SolidityBridge/RoadmapV15/EncodingUniqueness.lean` | Reused exact length/value byte-encoding uniqueness; no allocator or hash interpretation. |
| `Bridge/SolidityBridge/RoadmapV15/ReferenceReader.lean` | Reused actual pinned reader versus backend big-endian decoding. |
| `Bridge/SolidityBridge/RoadmapV15/P10/Linked*` | Linked-program jumps, entries, cycles, fallthrough and completion over charged fetched execution. |
| `Bridge/SolidityBridge/RoadmapV15/P10/Published*` | Published compiler certificates for checked arithmetic, bitwise, shift and order operations composed with fetched execution. |
## P1 runtime frames (producer checkpoint; [runtime-frame-p1.md](../feature-work/runtime-frame-p1.md))
| Module | Purpose |
|---|---|
| `Backend/InternalFlow/{RuntimeFrameBytes,RuntimeFrameCallAgreement,RuntimeFrameCapturedProgram,RuntimeFrameCapturedReference,RuntimeFrameCodeEquality,RuntimeFrameComposition,RuntimeFrameContext,RuntimeFrameFootprint,RuntimeFrameInterfaceV1,RuntimeFrameInterfaceV2,RuntimeFrameInterfaceV3,RuntimeFrameMutation,RuntimeFrameNested,RuntimeFrameNoneProducer,RuntimeFrameReference,RuntimeFrameReferenceProgram,RuntimeFrameRestore,RuntimeFrameRestoredRepresentation,RuntimeFrameResult,RuntimeFrameResultAgreement,RuntimeFrameSaved,RuntimeFrameSemantics,RuntimeFrameStack,RuntimeFrameTarget,RuntimeFrameTransport}` | Runtime frames of internal calls: saved and restored context, results, references and the frozen frame interfaces. |
| `Backend/InternalFlow/RuntimeFrameV3*` | Version-3 runtime frames: allocating, argument, guarded, recursive and unwinding call producers over actual execution. |
| `Backend/StructuredFlow/BranchSelector.lean`, `Backend/StructuredFlow/ExitSelector.lean`, `Backend/StructuredFlow/CoreScopes.lean`, `Backend/StructuredFlow/CoreSequence.lean` | Target branch/exit selectors and core-compiler scope adapters ([roadmap-g36-structured-flow](../feature-work/roadmap-g36-structured-flow.md)). |
| `Backend/StructuredFlow/{Branch,Exit,CoreScope,CoreSequence}Controls.lean` | Concrete selector, exit and scope controls. |
| `Backend/InternalDispatch.lean`, `Backend/InternalDispatch/Typed.lean`, `Backend/InternalDispatch/Agreement.lean`, `Backend/InternalDispatch/Chain.lean` | Typed dispatch tables, full-signature checks and the typed equality-guard chain (not emitted bytecode). |
| `Backend/InternalDispatch/FrozenV1.lean`, `Backend/InternalDispatch/FrozenV2.lean`, `Backend/InternalDispatch/FrozenV3.lean` | Dispatch consumers of the frozen P1 v1–v3 `Pending*` families; v3 transports an approved input through profile agreement and coverage. |
| `Backend/InternalDispatch/Controls.lean`, `Backend/InternalDispatch/FrozenV1Controls.lean`, `Backend/InternalDispatch/FrozenV2Controls.lean`, `Backend/InternalDispatch/FrozenV3Controls.lean` | Source-backed selector controls and refusals; empty-domain refusal for v3. |
## P9 checked call graphs and Source preservation/progress
See [p9-checked-callgraphs.md](../feature-work/p9-checked-callgraphs.md), [source-preservation-allocations.md](../feature-work/source-preservation-allocations.md) and [source-progress-checked.md](../feature-work/source-progress-checked.md).

| Module | Purpose |
|---|---|
| `Lowering/P9/ElaboratedCalls.lean` | `CallsOK` for one declaration of an actual elaborated program. |
| `Lowering/P9/ElaborationAdmission.lean` | Elaborator/body-certificate transport for call admission. |
| `Lowering/P9/InferenceCuts.lean` | Reusable exact cuts through the elaborator. |
| `Lowering/P9/DeclarationIdentity.lean` | Decidable equality of intrinsic source declarations. |
| `Lowering/P9/FragmentDecidable.lean` | Decision procedures for the existing call-closed value fragment. |
| `Lowering/P9/ProgramAdmission.lean` | `WholeProgram.check` and `check_sound`: a closed allowlist checked against the elaborated program derives `CallsOK`. |
| `Lowering/P9/FunctionCatalog.lean` | `functions`/`checkFunctions`: the complete function catalogue of a unit. |
| `Lowering/P9/CallControls.lean`, `Lowering/P9/AdmissionControls.lean`, `Lowering/P9/ProgramControls.lean`, `Lowering/P9/GraphControls.lean`, `Lowering/P9/RecursiveControls.lean`, `Lowering/P9/ReturnControls.lean`, `Lowering/P9/CatalogControls.lean` | Inhabited admission, two-function and recursive graphs, horizon timeouts, and refusals (no body, wrong return, missing leaf). |
| `Lowering/P9/OverrideControls.lean` | An elaborated inherited override: dispatch of the base declaration selects the derived body, and an abstract bodyless base dispatched to a concrete override. |
| `Source/Preservation/{AllocatingControls,AllocatingFragment,AllocationBodyControls,AllocationSites,ArrayLiterals,CallFrames,Combinators,Encoding,EncodingArguments,EncodingVariants,Expressions,Fragment,Frames,LocalFrames,MemberPacking,Memory*,NewArrayFragment,NewArrayFragmentControls,Reads,Reference*,ResultValidity,StatementFrames,Statements,ValueConversions}` | Memory-invariant preservation (`MemOK`) across Source evaluation, scopes and call frames. |
| `Source/Preservation/Controls.lean` and its `*Controls.lean` | Allocation, frame, caller-reference, storage-copy, array-literal and fragment controls. |
| `Source/Progress/{Aggregate*,Allocation*,ArithmeticBuiltins,Bound*,Builtin*,CallComposition,CallCompositionControls,CheckedPrograms,Controls,Effect*,EmitBuiltins,Forwarding*,Initialized*,InlineArrayParentControls,InlineArrayParents,LiteralBuiltinControls,LiteralBuiltins,NewArray,NewArrayControls,Parent*,Ready*,RecoveryBuiltin,ScalarBuiltinControls,StructParentControls,StructParents}` | Progress and memory preservation for elaborated programs, with admission consumers and refusal controls. |

## [P8 admission helper checkpoint](../feature-work/p8-admission.md)
| Module | Role |
|---|---|
| `Lowering/P8/{CheckedSyntax,DeclarationGraphAdmission,DeclarationGraphCheck,DeclarationGraphControls,DispatchCoverage,DispatchCoverageControls,EntryRootControls,EntryRoots,FailureContractV2,FieldAdmission,FrozenInterface,GraphSchema,GraphSchemaControls,ProducerAssembly,ResourceBoundary,ResourceContractLaw1,ScalarSchema,ScalarSchemaControls,ShapeSchema,ShapeSchemaControls,SourceAllSettings,SourceMetadata,SourceMetadata*,SourceObservationAdmission,SourceObservationControls,SourceProgram*,SourceResolutionControls,SourceResolutions}` | Frozen producer obligations, parse certificates and planned lowering for the producer side of the pipeline. |
| `Frontend/Admission/{Controls,ModifierRootControls,ModifierRoots,NameResolutionControls,NameResolutionRoots,Profile,Program*,RootObservations,Syntax*,Typed*}` | Admission classification of extracted uses and observation sites, with features and failures kept. |
| `Lowering/V07/Scalar.lean`, `Lowering/V07/DeclarationGraph.lean` | Integer value transport; `DeclarationGraph` between Source types and schemas. |
| `Source/FailureResources.lean` | Failure-point bound algebra; `no_horizon_retraction`; not wired into execution. |
| `Lowering/P8b/Frozen.lean`, `Lowering/P8b/P8aInterface.lean` | Frozen P8b consumer signatures over `Lowering` and P8a `Producer`; model instance `planLowering` in `P8/PlanWitness.lean`. |
| `Lowering/P8b/Domain.lean` | Structural pass/dom/agrees for a given emitter; `assemble`; wrong-emitter refutation. |
| `Lowering/P8b/Controls.lean` | Toy identity certificate, wrong-emitter refusal, loop divergence. |
| `Backend/FunctionValues/RuntimeConstruction.lean` | Bounded checkpoint; scope and retained premises are stated in the module. |
| `Backend/FailurePaths/{CheckedGuards,CheckedGuardsControls,FramedEmission,FramedEmissionControls,Guard*,LocalGuardSelection,LocalGuardSelectionControls,Logical*,ReasonCodec,ReasonCodecControls,Relational*,RuntimeGuard,RuntimeGuardControls,TransientCallback,TransientComposition,TransientSharing,TransientSharingControls}` | Failure-path checkpoints for internal calls and storage reads; scope and retained premises are stated in each module. |
| `Backend/Executable/{ConstructorArgumentObservations,ConstructorLocalArguments}` | Bounded checkpoint; typed scope and retained premises are in the module. |
| `Backend/StructuredFlow/{MappedCondition,MappedConditionControls}` | Bounded checkpoint; typed scope and retained premises are in the module. |
| `Lowering/G19/AssignmentReturnFlag.lean` | Bounded checkpoint; typed scope and retained premises are in the module. |
| `Calculus/StaticInvocation.lean` | Bounded checkpoint; typed scope and retained premises are in the module. |
| `Semantics/StaticInvocation.lean` | Bounded checkpoint; typed scope and retained premises are in the module. |
| `Roadmap/V16/H24Input.lean` | Explicit V16 input boundary for the published companion; no admission inhabitant. |
| `Backend/Executable/{CreationPatchOrder,CreationPatchOrderControls,CreationReturnInterfaceV1,CreationReturnInterfaceV1Controls}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Lowering/G19/{ConditionalStatement,ConditionalStatementControls,WhileReturn,WhileReturnControls}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/SignedDiv/{Contract,Controls,Execution,Origin,Selected}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Roadmap/V16/NativeParentConsumer.lean` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/Shifts/{Controls,General,Transport}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/Comparisons/{Agreement,Controls,LocalReads,Selected}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/UnsignedMul/{Controls,Execution,Selection,WideControls,WidthControls}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/SignedMod/{Controls,Selection,Source}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Frontend/NumericLiteralProofs/WordTable/Part00.lean` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Frontend/ExpressionUniqueness/{Families,Fragments,Refusals}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Frontend/ConstantDepth/Rank.lean` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Frontend/C3Exactness/{Controls,Trace}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Examples/{DecisionHashFamilyCheck,DecisionHashFiveChain,FixedArrayFloor}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/CheckedSub/*` | Checked uint256 subtraction: source, selected code, target, agreement and controls. |
| `Backend/CalldataPackets/RawUintN/Execution.lean` | Calldata uintN[] to memory copy; exact run, dirty-word revert, success iff all words fit. |
| `Backend/CalldataPackets/RawInt/{Controls,Execution}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Calculus/DecisionGivenHeapExtension.lean` | Extended given-heap decider always produces an answer (isSome); adds only the reflexive literal-read family. |
| `Calculus/DecisionGivenHeapReason.lean` | Only the syntactically reflexive single literal read family `box x. read(key) = read(key)`. |
| `Backend/CalldataPackets/RawAddress/{Controls,Execution}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Frontend/SolcJson/IrImport.lean` | Extractor reproduces an already-given lookup selection; no completeness of selectContract against lookup. |
| `Backend/CalldataPackets/RawUintN/Controls.lean` | Raw uintN[] calldata-to-memory decoding controls (no masking, dirty/truncated entries, uint248 top), no storage content. |
| `Calculus/FixedArrayFloor.lean` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/CalldataPackets/RawBool/{Controls,Execution}` | Bounded checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/SignedCast/CastSource.lean` | Existing Source local signed casts at all approved byte widths, retaining the exact input state. |
| `Backend/PrimitivePackets/SignedCast/Selected.lean` | Total public compiler selection at all approved signed byte widths, with no supplied certificate. |
| `Backend/PrimitivePackets/SignedCast/Target.lean` | Selected intrinsic execution with complete caller frame and separate SIGNEXTEND/Source-wrap equality. |
| `Backend/PrimitivePackets/SignedCast/Agreement.lean` | Source origin through selected code under explicit initial local-family and full representation premises. |
| `Backend/PrimitivePackets/SignedCast/CastControls.lean` | Populated narrowing/widening, boundary, both-pipeline and wrong-width/index/tail controls. |


