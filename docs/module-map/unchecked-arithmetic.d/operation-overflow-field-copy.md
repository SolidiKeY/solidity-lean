# Heterogeneous field-copy constructor layer

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowFieldCopy.lean` | Additive staged traversal and fuel induction against actual `Source.loadFields`, conditional on an explicit child-load correspondence law at every related reached state. Reuses reference carriers, sequencing laws and `DataListRep`. |
| `Examples/Lowering/Total/OperationOverflowFieldCopy.lean` | Controls for zero/positive-fuel empty lists, bool/address order at offsets 5 and 6, stateful child failure with exact revert bytes, tail timeout after effects, nonprojectable value retention and conditional state transport. |

The callback executes once per visited field at its dependent type and predecessor
fuel. The state relation must be established and preserved by the child law on
both success and failure; frame, heap and history claims are not inferred from
field traversal alone. Nonprojectable values remain in staged results. The local
ordinary correspondence premise is not a new `Request.Succeeds` restriction.

This helper does not discharge concrete `loadElem`/`loadMem` mutual recursion,
struct layout or complete struct-copy binding, arbitrary pending-state
correspondence, the closed evaluator, Source provenance/association, either
refinement, semantic or consumer adoption review, composition, or the parent's
remaining acceptance obligations. It does not prove `lowerLoopsCorrect` and
changes no canonical goal or frozen reference body. Adoption requires the
existing review route.
