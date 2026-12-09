| Module | Content |
|---|---|
| `Correctness/Lowering/Total/Pipeline/Allocation/ElabIntervals/StmtDeclarations.lean` | Branch-local allocation floors for actual declaration/write/call/tuple arms; explicit recursive callback obligations for the parent's induction toward `Solidity.Goals.lowerLoopsCorrect`. Uses immutable framework `63de95c529d816c2382fd896b265d562fc6da510`; no preprocessing or universal statement correctness claim. |
| `Examples/Lowering/Total/Pipeline/Allocation/ElabIntervals/StmtDeclarations.lean` | Concrete declaration, rebinding, tuple and exact-failure controls; tuple callbacks are explicit stand-ins. |
