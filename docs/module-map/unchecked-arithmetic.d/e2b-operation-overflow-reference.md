# Operation overflow reference: proposal only

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowReference.lean` | Unfrozen proposal with experimental scalar/raw-value carriers and local embedding, projection and extraction laws; no approved decoder exports. Generic writes, conversions, state/outcomes, snapshot history and RHS bookkeeping remain proposed. Closed evaluator/transitions and universal erasure/execution/observation/fuel laws remain unimplemented and unproved. |
| `Examples/Lowering/Total/OperationOverflowReference.lean` | Existing Source primitive control: a read returning `none` fails unchanged while a type-correct nonstatic write succeeds with its complete journaled state. Source helper controls also preserve a failing callee's complete global state while restoring outer locals, and distinguish journal/log rollback from heap restoration. Explicit conversion controls distinguish out-of-range literals from wrapping evaluated integers with complete returned states; a pending-scalar control returns `none` for an unrepresentable scalar. Raw-value controls preserve heterogeneous tuple/literal forms, literal extraction errors, negative amount conversion, pending integer amounts, nested projection failure and UDVT rejection. Placeholder controls retain the exact mismatched-frame error and unchanged state, with zero-horizon timeout preceding that check. These are conditional helper laws, not complete call-boundary, numeric missing-cell or overlay/Request correspondence claims. |

The full proposal is preserved in that module. Consumer REVISE remains binding;
H8465 selects the typed overlay; its detailed relations and assertion/catch model
still require review and proof. This
documentation checkpoint does not close `Solidity.Goals.lowerLoopsCorrect`.
