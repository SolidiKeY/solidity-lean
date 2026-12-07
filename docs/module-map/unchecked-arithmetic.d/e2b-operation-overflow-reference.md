# Operation overflow reference: proposal only

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowReference.lean` | Unimplemented, unproved, unfrozen contract proposal in the module documentation; no definitions or approved exports. Native/narrow stages, H8465 selected typed overlay, recursive erasure/execution/fuel obligations and required controls remain under review. |
| `Examples/Lowering/Total/OperationOverflowReference.lean` | Existing Source primitive control: a missing-cell read fails unchanged while a type-correct nonstatic write succeeds with its complete journaled state. No overlay or Request correspondence claim. |

The full proposal is preserved in that module. Consumer REVISE remains binding;
H8465 selects the typed overlay; its detailed relations and assertion/catch model
still require review and proof. This
documentation checkpoint does not close `Solidity.Goals.lowerLoopsCorrect`.
