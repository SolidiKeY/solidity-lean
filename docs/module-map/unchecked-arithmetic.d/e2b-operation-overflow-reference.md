# Operation overflow reference: proposal only

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowReference.lean` | Unfrozen candidate: value/local carriers and embedding, projection, extraction, scope, return-shape and pure literal conversion laws; no approved decoder exports. Generic write-receipt data and evaluated-operation compatibility are implemented; write execution, full conversions, state/outcomes, history and RHS bookkeeping remain proposed. Closed evaluator/transitions and universal erasure/execution/observation/fuel laws remain unimplemented and unproved. |
| `Examples/Lowering/Total/OperationOverflowReference.lean` | Checked controls preserve complete Source storage/subcall/rollback results, placeholder frame errors and zero-horizon timeout. Literal controls preserve implicit identity, explicit/fractional rejection and enum panic bytes, distinct from evaluated-integer wrapping. Reference controls distinguish memory/storage transport from heap/calldata byte reads, with exact errors and states. Carrier controls cover numeric bounds, literal/tuple structure, extraction errors, amounts, UDVT rejection, typed local writes, reversed argument installation, exact scope errors, return packaging, tuple extraction, and projection after discarding a pending prefix. These are local/helper laws, not complete overlay/Request correspondence or numeric missing-cell counterexamples. |
| `Correctness/Lowering/Total/OperationOverflowReference/{Values,Locals,Returns,Literals,Operations,Writes,ValueConversions}.lean` | Checked experimental carriers, local/parameter spines, raw returns, literal and explicit integer-value conversion helpers, evaluated-operation compatibility and generic write receipts. Public Candidate names are preserved; no full evaluator or adoption claim. |
| `Examples/Lowering/Total/OperationOverflowReference/Writes.lean` | Carrier controls retain ordinary Boolean/reference and pending numeric values without fake arithmetic receipts. Original-operation controls cover checked panic, unchecked wrapping, exact invalid-operator errors, power, operand order and complete-state lifting. No reachability or staged execution claim. |
| `Examples/Lowering/Total/OperationOverflowReference/ValueConversions.lean` | Explicit integer-cast controls distinguish literal rejection from evaluated wrapping, preserve complete Source state, and produce a projectable target from pending values. Signed high-bit wrapping concerns explicit casts only; no implicit transport or general dispatch claim. |

The full proposal is preserved in the [interface proposal](../operation-overflow-reference.md). Consumer approval covers precise
contract corrections only; implementation and semantic-owner approval remain outstanding;
H8465 selects the typed overlay; its detailed relations and assertion/catch model
still require review and proof. This
documentation checkpoint does not close `Solidity.Goals.lowerLoopsCorrect`.
