<!-- Generated from docs/module-map/capture.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
| `Examples/Lowering/Total/SuccessfulExpr/Capture/NameSelection.lean` | Kernel controls for actual capture branch selection and interval endpoints. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/Base.lean` | Capture allocation and the actual Source declaration inference steps. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/Rational.lean` | Actual Source inference or refusal for every successful raw rational tree. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/Metadata.lean` | Actual scalar-head capture preserves retained metadata observations and derives Source declaration and identifier inference, without assuming output rows or child inference. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/Reference.lean` | Named reference capture preserves arbitrary retained metadata and derives Source identifier inference. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/Rational.lean` | Rational capture boundaries and actual Source initializer conversion checks. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/Nominal.lean` | Nominal named-head capture preserves successful metadata mismatches and derives Source inference. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/Nominal.lean` | Actual contract/interface capture runs and nominal initializer refusal controls. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/UDVT.lean` | Scalar UDVT capture with actual Source inference, metadata classification and refusal boundaries. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/UDVT.lean` | Actual scalar UDVT capture and nominal refusal controls. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/Conditional.lean` | Conditional capture derives metadata transport and actual nominal child inference. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/Conditional.lean` | Conditional allocation and distinct nominal identity refusal controls. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ArrayRows.lean` | Array-child metadata transport preserves first-match observations and root-width omission. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/Index.lean` | Actual nested-array capture and declaration refusal controls. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/IndexedDeclaration.lean` | Exhaustive target resolution and declaration guards for actual array-head indexing. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/MemoryContext.lean` | Memory and calldata context transport derived from actual nested-array capture. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/MemoryDeclaration.lean` | Composed memory capture, retained contexts, identifier inference and declaration guards. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/MemoryIndex.lean` | Exact memory-array capture transitions, including mapping and freshness refusals. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/IndexedDeclaration.lean` | Array-index declarations exercise target resolution and both Source refusal guards. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/MemoryIndex.lean` | Actual nested memory-array capture, duplicate rows and Source location controls. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/FixedContext.lean` | Retained context correspondence for actual fixed-array reference captures. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/FixedDeclaration.lean` | Selected Source declaration correspondence for successful fixed storage capture. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/FixedIndex.lean` | Fixed-array capture keeps actual bounds, mapping and fresh-name refusal precedence. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/FixedSource.lean` | Fixed-array head inference derives the literal bound and retains declaration refusals. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/Fixed.lean` | Actual fixed-array captures, retained duplicate rows and distinct zero-length refusals. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/PrimitiveLocation.lean` | Primitive erasure witnesses preserve Source identity across declaration locations. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ScalarIndex.lean` | Primitive array reads recover their root width before attaching captured scalar metadata. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ScalarIndexContext.lean` | Actual scalar array capture derives width, retained context and unchanged Source identity. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ScalarIndexDeclaration.lean` | Scalar array capture connects its actual retained context to Source declaration guards. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ScalarIndexRows.lean` | Primitive array-index capture restores root width and preserves selected observations of arbitrary input rows. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/ScalarIndex.lean` | Actual scalar array reads retain first-match widths and exact capture metadata. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/Lookup.lean` | Retained contexts transport first-match local lookup to actual Source identifier inference. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/TupleComponents.lean` | Tuple-component preparation with an explicit identity callback; no full-hoisting claim. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/TupleContext.lean` | Actual two-component preparation derives both Source tuples and the captured context. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/Lookup.lean` | Deeper retained locals preserve first-match Source inference and shadowing. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/TupleComponents.lean` | Concrete component capture and tuple inference, with explicit callback and refusal boundaries. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/FreshName.lean` | Fresh-name passthrough uses parsed names and actual guards, independently of local synthesis. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/IntrinsicLookup.lean` | Intrinsic lookup selects the first parsed name, including distinct raw spellings that alias. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/NameSelection.lean` | Actual scalar child synthesis and Source inference retain the distinct-spelling alias branch. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/NameSynthesis.lean` | Arbitrary-depth intrinsic name selection discharges scalar child synthesis without spelling injectivity. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/FreshName.lean` | Parsed fresh names retain their spelling; intrinsic aliases are classified rather than excluded. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ReferenceContext.lean` | Selected reference-name capture preserves context and derives raw Source lookup outcomes. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ReferenceName.lean` | Selected memory-reference names retain the actual fresh bypass and mapping-refusal guards. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/ReferenceName.lean` | Arbitrary-depth reference names preserve actual rows, parsed aliases and mapping-refusal guards. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ScalarConversion.lean` | Elementary scalar declarations retain the actual initializer-conversion outcome. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ScalarLookup.lean` | Arbitrary-depth raw scalar lookup determines actual capture metadata without parsed-name injectivity. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ScalarRecapture.lean` | Actual scalar name recapture retains primitive mismatches and Source conversion refusal. |
| `Correctness/Lowering/Total/Decode/SuccessfulExpr/Capture/ScalarRetained.lean` | Arbitrary retained scalar rows preserve their Source interpretation through actual aligned name capture. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/ScalarRecapture.lean` | Deep address recapture preserves first-match metadata and actual Source conversion refusal. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/ScalarRetained.lean` | Deep bool and uint8 captures retain nonempty, noncanonical rows without scalar marker admission. |
| `Examples/Lowering/Total/SuccessfulExpr/Capture/ScalarLookup.lean` | Non-head scalar conversion, first-match shadowing and admitted parsed-name aliases. |
| `Correctness/Lowering/Total/Decode/CaptureReferenceIndex.lean` | Exact indexed-reference synthesis equations and refusal priority for storage mappings and storage/memory arrays. |
| `Examples/Lowering/Total/CaptureReferenceIndex.lean` | Variable and nonzero index controls, incompatible keys and bounds-before-key refusals; reuses landed zero-index results. |
