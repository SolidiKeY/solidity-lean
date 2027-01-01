| `Examples/Stress/StringsLib.lean` | Stress test, StringsLib: a production-style string library and label store through the standard automation; specifications of the state-changing functions, `labelOf` and string equality. |
| `Examples/Stress/StringsLib/Contract.lean` | The contract, imported from solc's AST of `StringsLib.sol`. |
| `Examples/Stress/StringsLib/Numbers.lean` | The functions that return a number, by their own clauses. |
| `Examples/Stress/StringsLib/Refusals.lean` | What the verifier refused or left open there, each as a small checked fact. |
| `Examples/Stress/StringsLib/Digits.lean` | The digits of a number and their reading, against core's `Nat.toDigits`. |
| `Examples/Stress/StringsLib/Words.lean` | `uint` operators evaluated on natural numbers. |
| `Examples/Stress/StringsLib/Run.lean` | Rules for the runs of the statements that build a string in memory. |
| `Examples/Stress/StringsLib/ToString.lean` | `toDecimalString` returns the decimal digits of its argument, on the run of the import. |
