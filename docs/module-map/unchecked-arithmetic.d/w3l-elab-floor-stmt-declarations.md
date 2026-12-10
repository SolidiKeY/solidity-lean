| Module | Content |
|---|---|
| `Correctness/Lowering/Total/Pipeline/Allocation/ElabIntervals/StmtDeclarations.lean` | Branch-local allocation floors for actual declaration/write/call/tuple arms; explicit recursive callback obligations for the parent's induction toward `Solidity.Goals.lowerLoopsCorrect`. Uses the landed counter-floor framework; no preprocessing or universal statement correctness claim. |
| `Examples/Lowering/Total/Pipeline/Allocation/ElabIntervals/StmtDeclarations.lean` | Concrete declaration, rebinding, tuple and exact-failure controls; tuple callbacks are explicit stand-ins. |
