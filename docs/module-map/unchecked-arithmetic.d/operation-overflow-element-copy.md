# Indexed element-copy constructor

| Module | Contract |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowElementCopy.lean` | `ElementCopy.loadElems_source` relates the staged constructor to actual `Source.loadElems` at each fuel, using a local child correspondence law and an arbitrary full-state relation preserved on success and failure. Exact Source errors and returned states are retained. Pointwise `DataRep` yields collection representation through the existing array constructor. |
| `Examples/Lowering/Total/OperationOverflowElementCopy.lean` | Controls cover zero-fuel empty timeout, positive empty traversal, ordered child calls, actual state transport, first and later errors, tail timeout, and retention of nonprojectable values, and successful-run collection representation with the actual returned-state relation. |

The raw traversal accepts every staged value and preserves staged-only failures.
The correspondence theorem's callback premise is a helper obligation at reached
related states; it is not a new `Request.Succeeds` restriction. Frame, heap and
history invariants follow only when included in the state relation and preserved
by the child law. The fuel equation comes from the actual constructor layer; no
closed-evaluator same-horizon equation is asserted.

The parent retains concrete `loadElem`/`loadMem` mutual recursion, discharge of
local callback premises, length acquisition and complete array-copy binding,
arbitrary pending-state correspondence, closed evaluation, Source provenance and
association, both refinements, semantic and consumer adoption reviews, composition
and remaining acceptance obligations. Existing Source definitions, frozen bodies,
canonical goals and interfaces are unchanged. This additive helper requires the
existing owner review route before adoption and does not prove `lowerLoopsCorrect`.
