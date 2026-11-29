<!-- Generated from docs/module-map/yul.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# Inline assembly (Yul)
| Modules | Purpose |
|---|---|
| `Yul.lean`, `Yul/Words.lean`, `Yul/Builtins.lean`, `Yul/Syntax.lean`, `Yul/ExpressionCheck.lean` | Yul library root; words, builtins, intrinsic syntax and checking ([VY1](../feature-work/inline-assembly-vy1.md)). |
| `Yul/BlockTyping.lean`, `Yul/ClosedRun.lean`, `Yul/OpenComposition.lean` | Block typing; closed fuelled execution; direct tier-A runner. |
| `Yul/WordLogic.lean`, `Yul/WordRules.lean`, `Yul/WordAdapterLogic.lean` | Shallow Lean-only word logic and raw-cell runner. |
| `Yul/RawSource.lean`, `Yul/RawSourceAdapter.lean` | Concrete bool-control Source statement adapters. |
| `Yul/Checks/**`, `Frontend/SolcJson/Yul*.lean` | Kernel controls and integer-oracle vectors; solc JSON ingress. |
| `Evm/MemoryLoopHorizon.lean`, `Evm/MemoryLoopFiniteHorizon.lean` (+`Controls`) | P5 all-depth and finite-horizon loop transport ([VY2](../feature-work/yul-physical-memory.md)). |
| `Evm/MemoryRecursiveDemandViews.lean`, `Evm/MemoryRecursiveDemandBounds.lean` | Typed recursive demand/cost cases and allocation-word bounds from computed finite heads and stopping bodies. |
| `Evm/MemoryRecursiveOneTurn.lean` | Stopping-body prefix-room reduction and full recursive loop transport with initial body room. |
| `Evm/MemoryRecursiveCert.lean`, `Evm/MemoryRecursiveCompile.lean`, `Evm/MemoryRecursiveSound.lean`, `Evm/MemoryRecursiveDispatch.lean`, `Evm/MemoryMixedLoop.lean` | Recursive and mixed-body loop certificates, compiler, correctness, dispatch fallback. |
| `Yul/Views/**` | Byte/word memory views, codecs, arrays, objects, heap inventories. |
| `Yul/Adapters/P6ByteWriteOrder{,Controls}` | Complete typed-frame disjoint byte-write commutation, metadata and empty-span controls. |
| `Yul/Adapters/MemoryBytes{,Controls}` | Exact byte-view/backend snapshot-copy and unchanged-map agreement; overlap controls. |
| `Yul/Adapters/RawPhysical{,Controls}` | Existing H11 raw-local frame to bounded P6 physical bytes; explicit readback boundaries and overlay administration |
| `Yul/Views/ComputedPlacement{,Controls}` | Checked actual-heap ordinary placement witness with exact unsupported/overflow accounting. |
| `Yul/Views/ComputedAllocation{,Controls}` | Actual Source allocation preserves computed old geometry and derives fresh extent and every-initial-H MemOK; target refinement remains separate. |
| `Yul/Views/ComputedAllocationWrite{,Controls}` | Incremental typed allocation encoding with computed geometry, whole-map/source identity and exact residual/ReservedOK transport. |
| `Yul/Views/MemoryImageOrder{,Controls}` | All existing typed image constructors: point locality, whole-map disjoint order, generic allocation/FMP order and actual Source program order. |
| `Yul/Views/MixedHeapOrder{,Controls}` | Complete typed-inventory encoding permutation/idempotence and actual unchanged source writeback, with derived separation and tail bounds. |
| `Yul/Views/InventoryDecodeOrder{,Controls}` | Fixed-candidate changed-snapshot visit permutations with exact None, actual Source result and sequential placement/history refresh. |
| `Yul/Views/InventoryCandidateOrder{,Controls}` | Derived owned-pointer candidate order, object decoder invariance, and complete candidate/visit writeback plus sequential refresh permutation. |
| `Yul/Views/InventoryReplay{,Controls}` | Successful changed-snapshot output profile and whole-source replay identity from actual type preservation and retained allocation history. |
| `Yul/Views/SnapshotHashBinding{,Controls}` | Actual source keccak after changed physical-snapshot writeback, using derived exact raw payload and preserved aliases. |
| `Yul/Views/CalldataHashBinding{,Controls}` | Actual calldata-local keccak with implicit memory allocation, clipped payload copy, complete source result and MemOK. |
| `Yul/Adapters/ComputedFrameHeap{,Controls}` | Computed geometry, canonical inventory and complete Source/frame roundtrip; allocator refinement remains separate. |
| `Yul/Adapters/**` | Source/frame-memory agreement with the P6 interface; writeback and slices. |
| `Yul/Compilation/**` | Target-side Yul compilation combinators: stack slots, lowering, opcodes, control ([VY3](../feature-work/inline-assembly-vy3.md)). |
| `Yul/Compilation/PureStatements.lean`, `Yul/Compilation/ScopedStatements.lean` | Intrinsic Yul skip/assignment/sequence and initialized/zero scope compilation; actual Yul evaluator/Scalar certificates, not full Source/G24 adequacy. |
| `Yul/Compilation/OpenExpressions.lean`, `Yul/Compilation/OpenStatements.lean`, `Yul/Compilation/ScopedRawStatements.lean` | Actual VY1 raw binding pack/evaluation/writeback consumers; same-fuel raw Yul/Scalar compilation, with typed Solidity/G24 embedding still open. |
| `Yul/Compilation/NormalControl.lean`, `Yul/Compilation/NormalStackTransport.lean` | Actual intrinsic nested-normal-control compiler evidence; complete stack-only block execution in the existing model, with native/Source/G24 adequacy open. |
| `Yul/Compilation/PhysicalStore.lean` | Actual VY2 byte-view/typed-image agreement with the existing constant-byte compiler slice; native/Source/G24/MemOK closure remains open. |
| `Yul/World/**` | Yul world interface: raw windows, observations, adapters, creation, lifecycle ([VY4](../feature-work/inline-assembly-vy4.md)). |
| `Lowering/P8/FailureProjection.lean`, `Lowering/P8/SourceRealization.lean` | Failure-plan operations on `FailureResources.Bound`; Source session machine; no P8a instance ([VY5](../feature-work/vy5-composition.md)). |
| `Yul/Composition/**` | Generic G01 stage composition with toy controls; P6 MSTORE/REVERT frame correctness. |
| `Yul/Views/NominalInventory.lean` | Bounded vy2-physical checkpoint; typed scope and retained premises are in the module. |
| `Yul/Views/NominalInventoryControls.lean` | Bounded vy2-physical checkpoint; typed scope and retained premises are in the module. |
| `Yul/Views/NominalInventoryLaws.lean` | Bounded vy2-physical checkpoint; typed scope and retained premises are in the module. |
| `Bridge/SolidityBridge/Yul/ControlCompleteness.lean` | Bounded vy3-compilation checkpoint; typed scope and retained premises are in the module. |
| `Bridge/SolidityBridge/Yul/ControlRealization.lean` | Bounded vy3-compilation checkpoint; typed scope and retained premises are in the module. |
| `Bridge/SolidityBridge/Yul/QuotientControl.lean` | Bounded vy3-compilation checkpoint; typed scope and retained premises are in the module. |
| `Bridge/SolidityBridge/Yul/QuotientControlControls.lean` | Bounded vy3-compilation checkpoint; typed scope and retained premises are in the module. |
| `Bridge/SolidityBridge/Yul/QuotientSelection.lean` | Bounded vy3-compilation checkpoint; typed scope and retained premises are in the module. |
| `Yul/World/SelfDestructBuiltin.lean` | Bounded vy4-world checkpoint; typed scope and retained premises are in the module. |
| `Yul/World/SelfDestructBuiltinControls.lean` | Positive and negative controls for the SelfDestructBuiltin binding; exclusions are stated in the binding module. |
| `Yul/Checks/LocalBoolDivergence.lean` | Constant-true noncompletion and false-condition/timeout controls from inhabited scoped bodies. |
| `Yul/Checks/LocalBoolWhile.lean` | Fuel-boundary, condition-effect, repeated-state and clean Source loop controls. |
| `Yul/LocalBoolDivergence.lean` | Bounded vy1-words checkpoint; typed scope and retained premises are in the module. |
| `Yul/LocalBoolWhile.lean` | Bounded vy1-words checkpoint; typed scope and retained premises are in the module. |
| `Yul/Checks/LocalBoolFor.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/LocalBoolFor.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/Yul/BranchModel.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Bridge/SolidityBridge/Yul/BranchModelControls.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Views/RetainedLocalAlias.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Views/RetainedLocalAliasControls.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |

| `Bridge/SolidityBridge/Yul/**` | VY3 concrete numeric instruction certificates, typed stack/frame and structured source/model lowering adapters; native/G24/full composition remains scoped ([lane](../feature-work/inline-assembly-vy3.md)). |

| `Bridge/SolidityBridge/Yul/LoopClassification.lean`, `Bridge/SolidityBridge/Yul/LoopSelection.lean`, `Bridge/SolidityBridge/Yul/LoopSelectionControls.lean` | Derived finite macro-prefix classification and concrete nested target-loop whole-iff selection; source/native horizons remain open. |

| `Bridge/SolidityBridge/Yul/JsonCompilation.lean`, `Bridge/SolidityBridge/Yul/JsonCompilationControls.lean` | Closed checked JSON word preparation to scoped instruction/model certificates; synthetic decoder, arithmetic and refusal controls. Source attachment, Body admission and full G24/native adequacy remain open. |

| `Bridge/SolidityBridge/Yul/ScopedControl.lean`, `Bridge/SolidityBridge/Yul/ScopedControlControls.lean` | Original Yul let/zero scopes with concrete normal structured bodies; exact source/target prefix entry and retirement, arbitrary caller tail and explicit depth-zero domain. |

| `Bridge/SolidityBridge/Yul/RecursiveScopes.lean`, `Bridge/SolidityBridge/Yul/RecursiveScopesControls.lean` | Original context/horizon-indexed recursive scope/branch/sequence compiler; same-horizon source and structured execution proofs with caller-tail preservation. |

| `Bridge/SolidityBridge/Yul/StructuredJson.lean`, `Bridge/SolidityBridge/Yul/StructuredJsonControls.lean` | Actual checked JSON to nested normal scope/switch compilation; unchanged same-horizon source/model certificates, separate admission/native/G24 obligations. |

| `Bridge/SolidityBridge/Yul/SwitchCompilation.lean`, `Bridge/SolidityBridge/Yul/SwitchCompilationControls.lean` | Original-case switch compiler component: single selector evaluation, ordered full-word matching, source/structured proofs and exact selector retirement before scoped body/default. |

| `Bridge/SolidityBridge/Yul/SwitchControl.lean`, `Bridge/SolidityBridge/Yul/SwitchControlControls.lean` | Original-statement sequence/conditional visitor over concrete switch and normal-body compilers; same-horizon source and whole-block structured execution with exact caller tails. |

| `Bridge/SolidityBridge/Yul/ScopedSwitch.lean`, `Bridge/SolidityBridge/Yul/ScopedSwitchControls.lean` | Original-statement lexical-scope adapter over concrete switch/control lowering; exact source horizons, initialized prefix entry/retirement and arbitrary caller-tail preservation. |

| `Bridge/SolidityBridge/Yul/NestedSwitch.lean`, `Bridge/SolidityBridge/Yul/NestedSwitchControls.lean` | Concrete mutual original-statement/case compiler constructing source and structured-target certificates; nested normal-word cases/defaults/scopes, exact horizons and caller-tail transport. |

| `Bridge/SolidityBridge/Yul/StructuredSwitchJsonControls.lean` | Synthetic actual JSON-to-nested-lowering/model controls, emitted-fixture prefix values and unchanged ingress refusals; exact fixture kernel certificate supplied by the NJ1 attachment module. |

| `Bridge/SolidityBridge/Yul/StructuredSwitchJsonKernelControls.lean` | Kernel-inhabited exact syntax/preparation/lowering plus packet reconstruction under the explicit remaining decoder equality; conditional constructors reused by the concrete NJ1 attachment. |

| `Bridge/SolidityBridge/Yul/StructuredSwitchJsonKernelAttachment.lean` | Exact original NJ1 decoder equality and unconditional fixed-fixture packet/compilation/source/model witnesses; existing decoder child equations, unchanged bounds20/16. |

| `Bridge/SolidityBridge/Yul/LoweredWhile{,Controls}.lean` | Actual `lowerWhile` emission to finite structured/model execution with exact pre-body/final guards; original pure AST leaf compiler witnesses, prefix/caller preservation and separate capacity/refusal controls. Not a Source FOR-loop or native/resource theorem. |

| `Bridge/SolidityBridge/Yul/NormalFor{,Controls}.lean` | Original intrinsic closed Yul normal FOR component preparation/emission; finite original evalLoop/for_ horizon proofs and matching structured/model execution, with explicit guards. Body-before-post dirty-word witness; not logical Source/G24 or native adequacy. |

| `Bridge/SolidityBridge/Yul/DirectMemory{,Controls}.lean` | Direct MSTORE versus VY2 byte view/materializer; real typed-image framing and canonical hash composition; exact all-prefix local capacity. Native host-writer/global MemOK/Source-G24 closure remains open. |

| `Bridge/SolidityBridge/Yul/ForSource.lean` | Shared original finite-loop source law with explicit normal body/post laws; concretely discharged by NormalFor and StructuredFor. No new source syntax or state. |
| `Bridge/SolidityBridge/Yul/StructuredFor{,Controls}.lean` | Branch/sequence-aware original FOR component compilation, finite closed-source/structured/model proofs; actual high-only-word branch and zero-exit witnesses. Full G24/native/admission/early-flow/divergence remains open. |

| `Bridge/SolidityBridge/Yul/ForPrefixes{,Controls}.lean` | Actual compiled FOR all-horizon source noncompletion and exact finite model macro-turn transport; real branch-bearing invariant, caller/frame preservation and whole selected noncompletion denotation. Not native prefixes/exception correspondence or general Source-G24. |

| `Bridge/SolidityBridge/Yul/ForCompletion{,Controls}.lean` | Extract first-zero count/normal output from any actual successful original FOR horizon; exact source-output to real emission/selected model transport without caller-supplied stopping count. Branch/zero/horizon/noncompletion controls; no native/G24/capacity adequacy. |

| `Bridge/SolidityBridge/Yul/StructuredUnique.lean` | Determinism of the unchanged finite StructuredExec relation, including branches/loops; no new target evaluator. |
| `Bridge/SolidityBridge/Yul/ForReflection{,Controls}.lean` | Recover guard/count/exact locals from actual finite FOR target evidence, then original source completion from structured/selected model success; full frame/pending-zero and noncompletion/capacity controls. Not native/G24 adequacy. |

| `Yul/Compilation/P20InterfaceV1{,Controls}.lean` | H26 closed-normal success interface: reuses real closed compiler certificates; uninstantiated G24 source/link/represented-success laws with genuine success and represented/payment-free witness fields. Not full P20 adequacy. |

| `Bridge/SolidityBridge/Yul/ForShape{,Controls}.lean` | Actual compiled FOR numeric operand/height and all-prefix capacities; exact existing BlockShape threshold h+2<=1024 for h>=5, separate ExpansionRoom and caller boundaries. No ControlCertificate.realize/native/G24 claim. |

| `Bridge/SolidityBridge/Yul/ScopedFor{,Controls}.lean` | Actual scope/switch component compilation within original FOR; concrete prepare/emission/selection, finite source/whole structured/model proofs, scoped-temp/order-sensitive dirty-word and early-flow refusals. Depth0/caller-only frame; full frontend/G24/native closure open. |

| `Bridge/SolidityBridge/Yul/ForCompletionSource.lean` | Shared original-loop completion induction with explicit normal source laws; actual old/new compiler clients discharge both premises, not a final simulation interface. |
| `Bridge/SolidityBridge/Yul/ScopedForCompletion{,Controls}.lean` | Actual scope/switch FOR source success at arbitrary horizon derives count/guards/normal exact output and selected-model transport; no supplied stopping count or minimum horizon. Source10/all-input witness and horizon/order refusals. |

| `Bridge/SolidityBridge/Yul/ScopedForReflection{,Controls}.lean` | Actual scope/switch FOR finite target-to-original-source reflection; source horizon recovered from target, exact raw locals/caller/full model frame and pending0. Model/native capacity separation and order refusals; no G24/native adequacy. |

| `Bridge/SolidityBridge/Yul/ScopedForAdequacy{,Controls}.lean` | Exact-output iff and all-horizon source noncompletion iff selected-model fault for actual closed normal scope/switch FOR packets; genuine literal-true unending compiler witness. Denotational model only, not native/G24/resource adequacy. |

| `Bridge/SolidityBridge/Yul/ScopedForPrefixes{,Controls}.lean` | Actual scope/switch FOR finite model macro-turn prefixes with exact raw locals/caller/full-frame preservation; separate concrete prelude execution, universal unending prefixes and bounded modular-wrap controls. Not fetched/native prefixes or G24/resource adequacy. |

| `Yul/Compilation/ShapeCapacity{,Controls}.lean` | Constructive actual scalar execution from intrinsic CodeShape, generic caller framing and static height lifting, exact all-boundary shifted capacity; actual last-slot dirty update and underflow/peak-overflow separation. Target preparation, not native/G24 adequacy. |

| `Yul/Compilation/ExpressionShapes{,Controls}.lean` | Actual literal/local/binary emitted-code operand certificates, with explicit primitive row and child metadata; original intrinsic SUB visitor/source/target, shifted DUP16, raw order/caller and capacity-versus-underflow controls. Not full native/G24/compiler coverage. |

| `Yul/Compilation/ArithmeticVisitorShapes{,Controls}.lean` | Actual successful ProducerExpressions arithmetic visitor/emission derives recursive operand metadata without public child/primitive-row assumptions; nested original MUL/ADD/SUB source/target, shifted access and peak-three controls. Wider visitors/native/G24 remain separate. |

| `Yul/Compilation/StatementVisitorShapes{,Controls}.lean` | Actual normal statement visitor/emission derives balanced CodeShape, closing RHS metadata/slot range/recursive children; dependent two-assignment source/target witness, shifted prefix/caller and peak-three controls. Wider control/native/G24 remain separate. |

| `Yul/Compilation/WordVisitorShapes{,Controls}.lean` | Actual word visitor/emission derives operand metadata for arithmetic, unsigned quotients, comparisons and unary word operations; mixed DIV/MOD/EQ/NOT source/target, universal zero-divisor/full-complement and access/capacity controls. Wider pure/native/G24 remain separate. |

| `Yul/Compilation/P20InterfaceV1.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/P20InterfaceV1Controls.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/CheckedAdd/Agreement.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/CheckedAdd/Controls.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/CheckedAdd/Selected.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/CheckedAdd/Source.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |
| `Backend/PrimitivePackets/CheckedAdd/Target.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Interfaces/P16.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Views/RetainedLocalAliasImage.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Views/RetainedLocalAliasImageControls.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Checks/LocalBoolDoWhile.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/LocalBoolDoWhile.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Views/RetainedCallerCoverage.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Views/RetainedCallerCoverageControls.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/ShapeCapacity.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/ShapeCapacityControls.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/World/CreationReturnWindow.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/World/CreationReturnWindowControls.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |

| `Yul/Compilation/ClzShapes{,Controls}.lean` | Operand shapes and exact every-boundary capacity for the existing256-step software CLZ; intrinsic Code packet, exact4867 size, dirty/zero/caller and underflow/1024-boundary controls. Explicit child-shape premise in lowering helper; no native/G24 closure. |

| `Yul/Compilation/ArityShapes.lean` | Existing copied-argument/inline/unary/ternary operand transport with explicit child/body metadata and physical rows; not function-frame or capacity correctness. |
| `Yul/Compilation/PureVisitorShapes{,Controls}.lean` | Actual full pure visitor success/emission derives recursive operand metadata, including ternary and software BYTE/CLZ; original closed-Yul source/target conjunction, separately capacity-checked packet, dirty-index and unbounded modular controls. No logical Source/G24/native closure. |

| `Yul/Compilation/PureAssignmentShapes{,Controls}.lean` | Actual full-pure assignment and two-assignment sequence operand producers, original closed-source/update/run transport and separately capacity-checked packets; dirty read-after-write and physical SWAP16 controls. Reuses the existing statement assignment proof; no general statement/native/G24 closure. |

| `Yul/Compilation/ScopedVisitorShapes{,Controls}.lean` | Actual scoped visitor success derives operand metadata for skip/sequence/full-pure assignment/singleton let/arbitrary zero prefixes; original closed-source/update/run, independently capacity-checked packets and nested/17-local access controls. Scope emission keeps its depthzero restriction; no native/G24/general-control closure. |

| `Yul/Compilation/NumericExecution{,Controls}.lean` | General success transport for unchanged ten-operator NumericMachine selection plus stack operations; real lowerer/original closed-Yul compiler consumers discharge scalar-run premises, preserve symbolic caller/nonstack fields. Actual21-instruction/all-ten-operator and scoped-update controls; no native/byte/PC/gas/capacity/G24 closure. |

| `Yul/Compilation/NormalNumericTransport{,Controls}.lean` | Whole numeric normal branch/sequence execution using existing compiler derivations and selector; same-horizon closed-Yul result, symbolic caller/newer-prefix preservation, high-bit/shifted-slot/refusal controls. Capacity, native execution and Source/G24 adequacy remain separate. |

| `Yul/Compilation/WordExecution{,Controls}.lean` | General unchanged WordMachine success transport, six additional word-step laws and real expression/statement source/compiler consumers; combined dirty-word, dependent-write, symbolic-tail and DUP16 controls. Native/resource and Source/G24 adequacy remain separate. |

| `Yul/Compilation/NormalWordTransport{,Controls}.lean` | Whole normally completing branch/sequence execution under the existing WordControl selector and actual compiler derivations; original closed-source result, raw EXP guard/EQ join, dependent writes, symbolic framing and shifted-slot controls. No native/resource/general-loop/G24 closure. |

| `Yul/Compilation/SignedExecution{,Controls}.lean` | General existing SignedMachine success transport consuming concrete signed producers plus WordExecution; original-source/compiler consumers, signed corner cases, dirty words, dependent writes, symbolic framing and shifted DUP16 controls. Native/resource and Source/G24 adequacy remain separate. |

| `Yul/Compilation/WhileWordExecution{,Controls}.lean` | Concrete unchanged word-selected lowerWhile turns, finite running prefixes/exits, whole model execution and all-prefix model fault; actual emitter consumer without abstract realization, raw-word counter/NOT/zero/boundary controls. No source-divergence/native/resource/G24 adequacy. |

| `Bridge/SolidityBridge/Yul/WordForExecution{,Controls}.lean` | Existing original normal FOR source theorem composed with concrete WordControl-selected prelude/loop execution, without abstract realization callback; general raw-local/newer/symbolic-tail, ordered post, horizon and access controls. Native/resource/Source-G24 closure remains separate. |

| `Yul/Compilation/WordBlockExecution.lean` | Forward actual finite StructuredExec transport under unchanged WordControl selection, one-sided branches and real loop witnesses; symbolic caller/nonstack preservation. No termination/failure iff/native/G24 claim. |
| `Bridge/SolidityBridge/Yul/WordStructuredCompilation{,Controls}.lean` | Actual nested scope/switch and scoped FOR source/compiler consumers of concrete structured word execution, without realization callbacks; original horizon13/10, selector mutation, lexical scratch, symbolic framing and skipped bad/endless-arm controls. |
| `Yul/Checks/LocalBoolDoDivergence.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/LocalBoolDoDivergence.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Views/RetainedCallerHeaders.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Views/RetainedCallerHeadersControls.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/FramedWordLowering.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/FramedWordLoweringControls.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/World/ReturndataByteLoad.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/World/ReturndataByteLoadControls.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Views/RetainedLiveCoverage.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Views/RetainedLiveCoverageControls.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/FramedControl.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/FramedControlControls.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/World/TerminalBuiltin.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/World/TerminalBuiltinControls.lean` | Bounded vy4-world checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Checks/LocalBoolUnchecked.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/LocalBoolUnchecked.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Checks/LocalBoolRepresentation.lean` | Scoped proofs and retained obligations for LocalBoolRepresentation. |
| `Yul/LocalBoolRepresentation.lean` | Proof-only exact-word relation for Boolean constructor differences. |
| `Evm/MemoryLoopHorizonRestriction.lean` | A finite capacity certificate can be restricted to any smaller requested horizon. |
| `Evm/MemoryLoopHorizonRestrictionControls.lean` | Both stopping and pending loops on the populated aliased-memory fixture consume the published counted relation at every horizon below a certified limit. |
| `Yul/Compilation/FramedBranch.lean` | Transport through the existing relative-skip conditional tail. |
| `Yul/Compilation/FramedBranchControls.lean` | Concrete branch-tail controls. |
| `Yul/World/PendingCoupling.lean` | H26 pending P19 producer interface. |
| `Yul/Checks/LocalBoolControlRepresentation.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/LocalBoolControlRepresentation.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Evm/MemoryLoopHorizonCost.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Evm/MemoryLoopHorizonCostControls.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/FramedConditional.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/FramedConditionalControls.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Checks/LocalBoolItemRepresentation.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/LocalBoolItemRepresentation.lean` | Bounded vy1-words checkpoint; typed scope and retained obligations are stated in the module. |
| `Evm/MemoryLoopHorizonCostGrowth.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Evm/MemoryLoopHorizonCostGrowthControls.lean` | Bounded vy2-physical checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/NormalFramedTransport.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/Compilation/NormalFramedTransportControls.lean` | Bounded vy3-compilation checkpoint; typed scope and retained obligations are stated in the module. |
| `Yul/World/LifecycleBalancesFit.lean` | BalancesFit through the EIP-6780 self-beneficiary burn, destruct transfer and finalization. |
| `Yul/Views/SourceBalanceExact.lean` | The actual evaluator's `BALANCE` of an instance returns its exact Nat balance under BalancesFit; a `2 ^ 256` balance is observed as `0` without it. |
| `Yul/Views/Generic/Plan.lean` | Intrinsic ownership preparation interface, checked Plan data and shared Plan laws; existing family APIs remain specialized abbreviations. |
| `Yul/Views/GenericFlow/Following.lean` | Intrinsic checked preparation and following over existing typed Plan constructors; shared freshness, readiness and preparation equations. |
| `Yul/Views/GenericFlow/FollowingLaws.lean` | Shared decoder-failure law for checked following; consumers avoid concrete dependent-match splitting. |
| `Yul/Views/GenericFlow/FollowingPlan.lean` | Shared intrinsic Plan adapter for checked following, preserving lazy state and journal and an explicit effective checker. |
| `Yul/Views/GenericFlow/Reads.lean` | Shared typed Plan read/preservation proofs and saved-header read equation; actual bank metadata remains explicit. |
| `Yul/Views/GenericFlow/Batch.lean` | Shared intrinsic Plan preparation runner and batch laws; exact failure-prefix state and finite request recursion are preserved. |
| `Yul/Views/GenericFlow/Banks.lean` | Shared typed Plan bank proofs for transaction finalization, transient cells and unchanged-word writeback; legacy Frame projections and static constructors remain compatible. |
| `Yul/OpcodeSpec.lean` | Pure universal opcode specifications (shifts, arithmetic, bytes/powers); `Goals/Plan.lean` wraps them as plan goals. |
| `Yul/RawFrameLogic.lean` | Intrinsic raw-local frame logic and transport used by P16; retained typed frame obligations remain explicit. |
| `Yul/Views/MemberDynamicLayout.lean` | Concrete member-dynamic environment, declarations and computed layout; serial elaboration piece. |
| `Yul/Views/MemberDynamicInitial.lean` | Original concrete member coordinates, headers, initial state, views and encoding. |
| `Yul/Views/MemberDynamicGrowth.lean` | Original checked first-growth operation and ownership plan. |
| `Yul/Views/MemberDynamicControls.lean` | Compatibility import for the member-dynamic fixture, initial facts and growth controls. |
| `Yul/Views/MemberDynamicSequencePrefix.lean` | Original signed and Boolean follow-up ownership-plan controls. |
| `Yul/Views/MemberDynamicSequenceClear.lean` | Original zero-length follow-up ownership-plan controls. |
| `Yul/Views/MemberDynamicSequenceRegrow.lean` | Original regrowth follow-up ownership-plan controls. |
| `Yul/Views/MemberDynamicSequence.lean` | Original complete-sequence MemOK, recovery, rollback, static and end-transaction facts. |
| `Yul/Views/DynamicJournalPrepare.lean` | Original dynamic journal registry, requests and preparation facts. |
| `Yul/Views/DynamicJournalCaller.lean` | Original actual dynamic caller sequence and observations. |
| `Yul/Views/DynamicJournalChild.lean` | Original actual child sequence, rollback, static, error and MemOK facts. |
| `Yul/Views/DynamicJournalControls.lean` | Original dynamic journal reencoding, reset, account, padding and path-isolation facts. |
| `Yul/Compilation/CompletionControls.lean` | General closed-normal completion from full transport, zero-prefix specialization and exact full-frame reasoning. |
| `Yul/Compilation/Artifact.lean` | Shared intrinsic normal-completion and typed-result certificates, actual-total-run constructors and exact producer images. |
| `Yul/Compilation/ArtifactPreparation.lean` | General certified one/two-stage and prefix selection, accepted-object totality and exact preparation-image laws preserving Some/None without runtime-failure semantics. |
| `Yul/Views/SourceGraphEndpoints.lean` | Isolated ordinary Source recursive uint256 mapping path to public typed graph slot endpoint; no value or reached-state adequacy claim. |
| `Yul/World/ReturndataByteLoad.lean`, `Yul/World/ReturndataByteLoadControls.lean` | Conditional published P6 load after actual function-level copy; exact byte framing and strict-bound controls, no concrete load producer. |
| `Yul/World/CreationReturnWindow.lean`, `Yul/World/CreationReturnWindowControls.lean` | Conditional P14 returned-runtime linked-address windows with derived bounds and concrete constructor controls; not CREATE caller returndata. |

| `Yul/World/LoadV2Port.lean` | H274 general word-image inverse and actual cell-indexed V2 PUSH/MLOAD execution; compiler origin and consumer freeze remain pending. |
| `Yul/Composition/SourceCatchBinding.lean` | Actual Source raw-bytes try/catch allocation and canonical rethrow: complete-state all-byte/all-horizon≥3 proof, old/new heap readback and scoped controls; no native/physical/full-Yul adequacy. |

| `Yul/Composition/MonetaryLifecycleControls.lean` | H19 whole-Nat lifecycle payment/rollback and wide-balance refusal/self-beneficiary controls with nonempty caller journal; no world adequacy claim. |
| `Yul/DirtyReadback.lean` | Readback of dirty LOCAL words into Source locals (user decision H109): `cleanWord` cleans a dirty `uintN`/`intN`/`bool` word as solc 0.8.38 does in both pipelines (wrap into the width; `bool` = nonzero), `readbackFrom`/`frame` read a raw frame back against its clean backup (untouched locals keep their value; a dirty local of another type refuses). Evidence: [`tests/evm-reference/dirty-locals.json`](https://github.com/SolidiKeY/solidity-lean-coord/blob/b439c8cb656bec288415675d92884626ef965492/evidence/plan-x1e-classify-rest-1116/x1e-classify-rest/tests/evm-reference/dirty-locals.json). |
| `Yul/Checks/DirtyReadbackControls.lean` | Controls of `DirtyReadback`: one positive per type family and pipeline matching the recorded solc evidence, frame readback of `LocalBlock`'s `dirtyTwo`/`dirtyFalse`, a refused dirty `bytes1`, coherence refusals kept. |
| `Yul/Layout/Geometry.lean` | `geometry`, the 13 leaf fields of `Shrink.Geometry` for the one layout view: packed slot scalars (`slotField`), memory words with the `cleanDirty` mask, the pinned length, data, key, element and member placements, slot `bytes` at `keccak(slot)` with a length-independent data footprint, inline memory objects (`memSize`) with a two-word header (length, data address) for a nested dynamic member (`indirect`, `dataLoc`). No allocator and no `LayoutView`. |
| `Yul/Layout/Geometric.lean` | `geometric`: `geometry` satisfies all 8 fields of `Shrink.LayoutView.Geometric`, for every allocator. |
| `Examples/YulLayout/Geometry.lean` | Checks of `geometry` and `geometric` on small concrete inputs; every declaration is used. |
| `Yul/Layout/Laws/Read.lean` | `local_read`: `Shrink.LayoutView.Laws.local_read` for `geometry`, for every layout, location, parameters and pair of states: a read depends only on the cells of `geometry.cells` taken in the first state. One mutual recursion over the layout; the length footprint fixes the length and the data location of a dynamic array or `bytes`. |
| `Examples/YulLayout/LawsRead.lean` | Check of `local_read` at `.scalar 32`: a memory word read sees only the 32 bytes of its word. |
| `Yul/Layout/Laws/Write.lean` | The write laws of `geometry`, stated as the same-named `Shrink.LayoutView.Laws` fields: `illTyped` (an ill-typed write fails), `write_total` (a fitting mapping-free storage or transient write succeeds) and `frame` (a write changes cells of the written footprint only). They mention no allocator. |
| `Examples/YulLayout/LawsWrite.lean` | Each write law as the `Laws` field of a view over `geometry`, and one concrete use of each. |
| `Yul/Layout/Laws/WriteRead.lean` | `write_read`: `Shrink.LayoutView.Laws.write_read` for `geometry`, for every layout, location, tree, parameters and pair of states: a fitting tree whose write succeeds and whose written footprint is `Separated` is read back. A mutual recursion over the written tree; a sibling element or field, and the length word of a dynamic array, survive the later writes by `frame` and `local_read`, since a read footprint lies in the written footprint. It mentions no allocator. |
| `Examples/YulLayout/LawsWriteRead.lean` | `write_read` as the `Laws` field of a view over `geometry`, and its use, given a successful write, on a word, on a memory `bytes` object and on two sibling memory words. |
| `Yul/Layout/Alloc.lean` | `alloc`, the bump allocator of the layout view: the free-pointer word advanced by `allocSize`, then the tree written at the old free pointer (`allocAt`), refused below the reserved words or past `2 ^ 256`. A root `bytes` is `geometry.write` (the image of `byteAllocationView`), a root dynamic array its length word and elements. `put`, `putElems` and `putFields` write nested values inline and build the indirect header (length, data address) of a nested dynamic array or `bytes`, which `geometry.write` refuses, with the data out of line at a tail pointer advanced by `tailSize`. |
| `Yul/Layout/View.lean` | `view`, the one `Shrink.LayoutView` (`geometry` with `alloc`), and `view_geometric`, the transcription check `geometric` at that allocator. |
| `Yul/Layout/Laws/Alloc.lean` | `alloc_read` and `alloc_total`: the same-named `Shrink.LayoutView.Laws` fields at `view`. Read after allocation is a mutual recursion over the placed tree (`put_spec`): a placed value changes only the inline and out-of-line bytes it owns, and every state that agrees with the result there reads the tree back with a footprint inside them. Totality is `put_total` with the size bound `size_le` (at most 64 bytes per unit of `Tree.weight`). |
| `Yul/Layout/Laws.lean` | `view_laws : view.Laws`, assembled from `local_read`, `write_read`, `write_total`, `illTyped`, `frame`, `alloc_read` and `alloc_total`. |
| `Examples/YulLayout/View.lean` | Checks of the layout view: sizes and placements of the allocator on small trees, `view_geometric` on a packed element, both allocation laws as `Laws` fields at `view`, an allocation of `bytes[1]`, read after allocation of a `uint[][]` through `view_laws`, and the `byteAllocation` instance statement at `view`. |
| `Yul/Layout/ScalarPilot.lean` | `scalarPilot`: `geometry` satisfies all 4 fields of `Shrink.LayoutView.ScalarPilot`, for every allocator; `scalarPathRead` and `scalarPathWrite` in both slot regions through the `.scalar` case of `Geometry.read`/`Geometry.write`. |
| `Examples/YulLayout/ScalarPilot.lean` | Checks of `scalarPilot` on small concrete inputs: a transient path read, a storage path write, a memory word and a one-byte slot footprint. |
| `Yul/Layout/Instances/Allocation.lean` | `Instances.byteAllocation`, `Instances.objectAllocation`: the two allocation fields of `Shrink.LayoutView.Instances` for `view` (the bump allocator `alloc`), each with the field's statement. A blob allocated at the free pointer is `byteAllocationView`; an existing object allocation (`objectAllocationView`: bytes, string, array with or without a length word, struct of words) is `alloc` of its shape's layout at the same base to the same image. `alloc` stores words first word first and `wordListView` last word first; the stores are disjoint. |
| `Examples/YulLayout/InstancesAllocation.lean` | Checks of the two allocation instance facts on small concrete inputs; each is used. |
| `Yul/Layout/Instances/Memory.lean` | `Instances.wordList`, `Instances.memberArray`, `Instances.bytesObject`, `Instances.enumerated`: the four memory fields of `Shrink.LayoutView.Instances` for `geometry` (a fixed word array, a member array with or without a length word, a bytes object, the enumerated placed heap), each with the field's statement. `enumerated` reads the stored length word of a live dynamic object back from the image before it uses `Placement.separate`. |
| `Examples/YulLayout/InstancesMemory.lean` | Checks of the four memory instance facts on small concrete inputs; each is used. |
| `Yul/Layout/Instances/Storage.lean` | `Instances.scalarPath`, `Instances.apart`, `Instances.cells`: the three storage fields of `Shrink.LayoutView.Instances` for `geometry` (a scalar path in storage, path separation as footprint disjointness, the persistent and transient paths of one frame), each with the field's statement. `scalarPath` and `cells` are `scalarPathRead` of `scalarPilot`; `apart` reads the scalar footprint off the pilot's `scalar` field. |
| `Examples/YulLayout/InstancesStorage.lean` | Checks of the three storage instance facts on small concrete inputs; each is used. |
| `Yul/Layout/Pilot.lean` | `pilot_correct`: `Solidity.Goals.yulLayoutPilot` at `view`, from `view_laws` and `scalarPilot alloc`. |
| `Examples/YulLayout/PilotScalar/Frame.lean` | H517 pilot, frame group of `Yul/Views/ScalarWriteback.lean`: `patchScalarSlot_other_field`, `Field.lowByte_other`, `patchScalarSlot_unowned_byte` and `encodeScalarPath_residual`, with the original statements, from the `frame` and `local_read` fields of `view_laws` and `scalarPilot` (a slot view read as the storage of `phys`; `write_patch`, `write_byte`). The originals stay. |
| `Examples/YulLayout/PilotScalar/Path.lean` | H517 pilot, path group of `Yul/Views/ScalarWriteback.lean`: `patchScalarSlot_find`, `encodeScalarPath_view`, `canonicalPathWriteback_unchanged`, `canonicalPathWriteback_result_view` and `encodeScalarPath_unchanged`, with the original statements, from `write_read`, `frame` and `scalarPilot` (`read_written`, `path_read`, `write_same`). The source-side facts of the original file are used, not re-derived. |
| `Yul/StatefulRun.lean` | Additive storage, byte-memory, calldata and termination execution; fuel-preserving compatibility with ClosedRun/OpenRun and pure-root agreement. Frozen API v1 (reviewed by df-yul; later changes add versioned pairs, never edit these): `Machine`, `Machine.empty`, `Result`, `Signal`, `Exec`, `runClosed`, `runOpen`, `run`, `runClosed_agrees`, `runClosed_machine`, `runOpen_agrees`, `run_pure`. |
| `Yul/StatefulImport.lean` | Certifying solc runtime-object import, explicit admission refusals, namespaced JSON driver and executable regression suite (`driver ["--self-test"]`). Frozen API v1: `Imported`, `parse`, `Imported.run`, `Imported.provenance`, `supported`, `selfTest`, `driver` and its argument list and JSON reply; `scripts/differential-yul/Driver.lean` is the executable entry. |
| `Yul/Views/ScalarArrayDecode.lean` | Exact element-word soundness of the existing callback array decoder, shared by the fixed and nominal instances. |
| `Yul/Layout/Main.lean` | `view_instances` (the nine per-shape instances) and `view_correct`, which closes the `yulLayoutView` goal. |
