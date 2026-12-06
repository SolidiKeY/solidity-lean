| Module | Purpose |
| --- | --- |
| `Correctness/Lowering/Total/Decode/FullDomain/ExpressionRoots.lean` | Syntax-only finite direct roots, unchanged legacy indices and a separate typed-send destination; finite structural paths over `RawExpr.parts`, exact lookup and structural coverage. |
| `Examples/Lowering/Total/FullDomainExpressionRoots.lean` | Kernel-checked executed controls for a typed-send destination with nested allocation, tuple holes, and loop annotation order. |

The root and path coordinates describe raw syntax only. They do not associate
Source occurrences or authorize semantic input. Parent integration must separately
retain packet enumeration, provenance, fixed decoding, erasure, checkedness,
recursive sufficiency, owner/consumer review and both refinements.
