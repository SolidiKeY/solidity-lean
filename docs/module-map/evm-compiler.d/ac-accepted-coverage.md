| `Goals/TotalWide.lean` | Exact eleven-recognizer union at a fixed base and fresh fragment; acceptance with conditional static refusal (H1658), including separate candidate and selected-result bounds. |
| `Examples/Goals/TotalWide.lean` | Goal-status guard and raised constructor-name coverage ratchet: 25 of 36, up from the intrinsic t0 domain's 14. |
| `Backend/CompilerTotalWideCommon.lean` | Public first-success selection, exact union equivalence, numeric refusal characterization, and shared branch-totality argument. |
| `Backend/CompilerTotalWide.lean` | Aggregate accepted-language theorem for all eleven branches. |
| `Backend/CompilerTotalWideCore.lean` | Core branch domain acceptance and exact candidate/public refusal boundaries. Preserves `ProgOk []` and the original `compiler_total` guarantee. |
| `Backend/CompilerTotalWideMemory.lean` | Memory branch domain acceptance and exact candidate/public refusal boundaries. |
| `Backend/CompilerTotalWideReferenceArrays.lean` | ReferenceArrays branch domain acceptance and exact candidate/public refusal boundaries. |
| `Backend/CompilerTotalWideObjects.lean` | Objects branch domain acceptance and exact candidate/public refusal boundaries. |
| `Backend/CompilerTotalWideConstruction.lean` | Construction branch domain acceptance and exact candidate/public refusal boundaries. |
| `Backend/CompilerTotalWideMemoryLoops.lean` | MemoryLoops branch domain acceptance and exact candidate/public refusal boundaries. |
| `Backend/CompilerTotalWideMemoryLoopScopes.lean` | MemoryLoopScopes branch domain acceptance and exact candidate/public refusal boundaries. |
| `Backend/CompilerTotalWideMemoryCalls.lean` | MemoryCalls branch domain acceptance and exact candidate/public refusal boundaries. |
| `Backend/CompilerTotalWideMemoryCopy.lean` | MemoryCopy branch domain acceptance and exact candidate/public refusal boundaries. |
| `Backend/CompilerTotalWideFixedMemory.lean` | FixedMemory branch domain acceptance and exact candidate/public refusal boundaries. |
| `Backend/CompilerTotalWideCopyConstruction.lean` | CopyConstruction branch domain acceptance and exact candidate/public refusal boundaries. |
| `Backend/CompilerTotalWideStructuralSyntax.lean` | Independent simple-value and memory struct-pointer syntax foundations; no compiler-success, emitted-code, semantic-certificate or resource premise. |
| `Backend/CompilerTotalWideCoreSyntax.lean` | Independent alias-state, path, value, target, argument, binding, storage-copy, push-initializer and call-return domains; no recognizer-success premise. |
| `Examples/Goals/StructuralTotalWide.lean` | Positive and negative source-domain boundary controls and open pin for the distinct structural goal; recognition proofs remain pending. |
| `Backend/CompilerTotalWideCoreProgramSyntax.lean` | Independent core statement/program domains with exact alias transitions and syntactic effects; recognition proofs pending. |
| `Backend/CompilerTotalWideMemorySyntax.lean` | Independent finite-memory values, ordinary targets and restricted capture targets; no compiler-success premise. |
| `Backend/CompilerTotalWideMemoryShapes.lean` | Independent finite defaults, field-copy checks, memory initializers, writes and deletion shapes. |
| `Backend/CompilerTotalWideMemoryProgramSyntax.lean` | Independent finite-memory statement/program domains with exact alias transitions. |
| `Backend/CompilerTotalWideReferenceArraySyntax.lean` | Independent dynamic reference-pointer and reference-array statement/program domains. |
| `Backend/CompilerTotalWideObjectSyntax.lean` | Independent object pointers, values, sources and statement/program domains for both array layouts. |
| `Backend/CompilerTotalWideLoopSyntax.lean` | Independent memory-loop and scoped-loop domains with finite bodies and exact restored alias knowledge. |
| `Backend/CompilerTotalWideConstructionSyntax.lean` | Independent construction defaults, allocation shapes and statement/program domain; preserves literal-zero admission. |
| `Backend/CompilerTotalWideFixedSyntax.lean` | Independent fixed-memory storage-copy domain with exact alias invalidation and restricted scopes. |
| `Backend/CompilerTotalWideCopyConstructionSyntax.lean` | Independent sequential construction/copy union; scopes retain the fixed-copy language. |
| `Backend/CompilerTotalWideMemoryCopySyntax.lean` | Independent memory-to-storage copy grammar with primitive-only struct defaults and recursive family scopes. |
| `Backend/CompilerTotalWideCallsSyntax.lean` | Independent call expansion grammar at exact source call height, retaining the public push guard. |
| `Goals/StructuralTotalWide.lean` | Distinct exact eleven-family structural-totality goal, bidirectional admission, original-fragment inclusion and candidate/selected refusal boundaries. |
| `Backend/CompilerTotalWideLeaves.lean` | Bidirectional executable recognition for simple values and legacy memory pointer syntax. |
| `Backend/CompilerTotalWideAliasState.lean` | Exact arbitrary-list alias/fragment conversion, lifecycle transitions and read-test correspondence. |
| `Backend/CompilerTotalWideCoreOperands.lean` | Exact bidirectional recognition for core paths, locations and values under arbitrary alias knowledge and free-path mode. |
| `Backend/CompilerTotalWideCoreSelectors.lean` | Exact target, scalar-argument and priority-sensitive binding recognition; call returns preserve arbitrary caller knowledge lists. |
| `Backend/CompilerTotalWideCoreSources.lean` | Exact storage assignment and push selector admission, retaining static-copy offsets and primitive-only empty initializers. |
| `Backend/CompilerTotalWideCoreEffects.lean` | Exact push, payment and shrink effects for independent core statement/program derivations. |
| `Backend/CompilerTotalWideCoreRecognition.lean` | Forward core statement/program recognition with exact arbitrary-list alias outputs, calls and quiet loops. |
| `Backend/CompilerTotalWideCoreConverse.lean` | Complete core recognizer converse and exact statement/program output equivalences for arbitrary alias knowledge. |
| `Backend/CompilerTotalWideStructuralCore.lean` | Independent core-domain/candidate equivalence, structural core branch totality with both conditional refusal bounds, and unchanged ProgOk guarantee. |
| `Backend/CompilerTotalWideMemoryValues.lean` | Bidirectional finite-memory value recognition, including core operands, recursive memory indices and pointer fast cases. |
| `Backend/CompilerTotalWideMemoryTargets.lean` | Exact finite-memory increment-target recognition with recursive pointer paths and simple-index boundaries. |
| `Backend/CompilerTotalWideMemoryCaptures.lean` | Bidirectional captured-increment recognition with local receiver restrictions and exact input-fragment preservation. |
| `Backend/CompilerTotalWideMemoryDefaults.lean` | Exact independent finite-default syntax for types, ordered fields and executable default-code selection. |
| `Backend/CompilerTotalWideMemoryCopyFields.lean` | Ordered checked-copy-field correspondence with exact field lookup and offset boundaries. |
| `Backend/CompilerTotalWideMemoryRebind.lean` | Exact finite-memory rebinding recognition and preserved input fragment for alias, allocation and root-struct copy. |
| `Backend/CompilerTotalWideMemoryDeclare.lean` | Exact explicit/default memory-declaration recognition and extended input fragment. |
| `Backend/CompilerTotalWideMemoryWrites.lean` | Bidirectional finite-memory store recognition for primitive elements/fields and reference fields, preserving aliases. |
| `Backend/CompilerTotalWideMemoryDelete.lean` | Exact memory-deletion correspondence with preserved aliases and existing reference-allocation guards. |
| `Backend/CompilerTotalWideMemoryCompound.lean` | Compound-assignment and discarded-increment recognition in both directions, preserving the input fragment. |
| `Backend/CompilerTotalWideMemoryRecognition.lean` | Forward complete memory statement/program recognition with exact alias transitions. |
| `Backend/CompilerTotalWideMemoryCertificates.lean` | Alias restriction/meet decoding and captured-increment certificate inversion. |
| `Backend/CompilerTotalWideMemoryConverse.lean` | Complete memory certificate inversion and exact statement/program recognition graphs. |
| `Backend/CompilerTotalWideStructuralMemory.lean` | Independent memory-domain equivalence and branch totality with candidate and selected conditional refusal bounds. |
| `Backend/CompilerTotalWideReferencePointers.lean` | Exact reference-pointer recognition with dynamic reference indexing and core index expressions. |
| `Backend/CompilerTotalWideReferenceRecognition.lean` | Independent reference-array statement/program recognition in both directions with exact arbitrary alias outputs. |
| `Backend/CompilerTotalWideStructuralReferenceArrays.lean` | Independent reference-array domain equivalence and branch totality with both conditional refusal characterizations. |
| `Backend/CompilerTotalWideStructuralObjectPointers.lean` | Object-pointer syntax and recognition correspondence for both array layouts with core index operands. |
