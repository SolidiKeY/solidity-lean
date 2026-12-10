| `Solidity/Correctness/Lowering/Total/Decode/RegisteredAnnotation.lean` | Registered inference, guarded named selection and local-context transport; re-exports provenance. |
| `Solidity/Correctness/Lowering/Total/Decode/RegisteredAnnotation/Provenance.lean` | Raw trees, modes, placement and full producer/hoist state, memo and failure receipts. Global semantic correspondence remains open. |
| `Solidity/Correctness/Lowering/Total/Decode/AnnotatedExpr.lean` | Resolved evaluation, Source inheritance, occurrence queries and mode/context transport through actual helper/conversion paths. |
| `Solidity/Examples/Lowering/Total/AnnotatedExpr.lean` | Wrapping, conversions, both pipelines, folding and named-selection controls. |
| `Solidity/Examples/Lowering/Total/AnnotatedExpr/Provenance.lean` | Descendant modes, placement, producer receipts and callback/context controls; imports RegisteredAnnotation independently. |
| `Solidity/Correctness/Lowering/Total/Decode/AnnotatedExpr/Mode.lean` | Structural mode paths and complete subtree replacement; re-exported by AnnotatedExpr. |
