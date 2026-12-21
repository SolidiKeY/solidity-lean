# Operation overflow reference: proposal only

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowReference/{Values,Locals,Returns,Literals,Operations,Writes,ValueConversions}.lean` | Checked experimental carriers, local/parameter spines, raw returns, literal and explicit integer-value conversion helpers, evaluated-operation compatibility and generic write receipts. Public Candidate names are preserved; no full evaluator or adoption claim. |

The full proposal is preserved in the [interface proposal](../operation-overflow-reference.md). Consumer approval covers precise
contract corrections only; implementation and semantic-owner approval remain outstanding;
The typed overlay is selected; its detailed relations and assertion/catch model
still require review and proof. This
documentation checkpoint does not close `Solidity.Goals.lowerLoopsCorrect`.
