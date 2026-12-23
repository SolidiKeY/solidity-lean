# Heterogeneous field-copy constructor

| Module | Contract |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowFieldCopy.lean` | `FieldCopy.loadFields_source` relates the staged field-list constructor to actual `Source.loadFields` at each fuel, for every heterogeneous field-type list and starting offset, using a local child correspondence law and an arbitrary full-state relation preserved on success and failure. Field `i` is loaded at its own dependent type before the tail at `i + 1`. Exact Source errors and returned states are retained; `DataListRep` is built from the existing `nil`/`cons`/`value` constructors, and `FieldCopy.struct_rep` wraps it with the existing struct constructor. |
| `Examples/Lowering/Total/OperationOverflowFieldCopy.lean` | Controls cover zero-fuel timeout on empty and nonempty lists, positive empty traversal, heterogeneous (including concrete `bool`/`uint256`) lists at nonzero offsets with ordered child calls and actual state transport, first and later failures with exact payloads, tail timeout, retention of nonprojectable values, successful-run struct representation, failure transport and exclusion of mixed outcomes. |

The raw traversal accepts every staged value and preserves staged-only failures.
The correspondence theorem's callback premise is a helper obligation at reached
related states; it is not a new `Request.Succeeds` restriction. Frame, heap and
history invariants follow only when included in the state relation and preserved
by the child law. The fuel equation comes from the actual constructor layer; no
closed-evaluator same-horizon equation is asserted.

The parent retains concrete `loadElem`/`loadMem` mutual recursion, discharge of
local callback premises, struct layout and complete struct-copy binding,
arbitrary pending-state correspondence, closed evaluation, Source provenance and
association, both refinements, semantic and consumer adoption reviews,
composition and remaining acceptance obligations. Existing Source definitions,
frozen bodies, canonical goals and interfaces are unchanged. This additive
helper requires the existing owner review route before adoption and does not
prove `lowerLoopsCorrect`.
