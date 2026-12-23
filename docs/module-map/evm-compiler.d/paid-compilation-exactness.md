| `Backend/Payments/CoreExact.lean` | The core compiler with no refused-payment outcome (`compile_paid`, `compile_success`, `compile_revert`, `compile_storage_paid`); `Sim` carries the joint world/payment relation. |
| `Backend/Payments/CompilerExact.lean` | `AgreesExact`, `correct_exact` and the compiler-success theorem `compile_success` over every `Compilation` result. |
| `Backend/Payments/Versioned.lean` | V2: `Compilation.AgreesV2`/`correct_v2`, `compile_correct_v2`, `_of_v2` migration lemmas to the frozen statements, empty payment branches. |
| `Backend/Payments/VersionedControls.lean` | V2 witnesses and controls on `payOwner`: joint satisfiability, success and refusal on both sides, the oracle premise carrying the weight. |
| `Backend/Payments/Headlines.lean` | V2 of `Theorems.compiler_correct`/`compiler_checked` in their notation, with migration lemmas and pinned axioms. |
