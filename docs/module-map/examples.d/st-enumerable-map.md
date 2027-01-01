| `Examples/Stress/EnumerableMap.lean` | Stress test: an owner-managed enumerable map (key array, one-based index, swap-and-pop removal), its clauses by `sol_prove`, and when its calls revert. |
| `Examples/Stress/EnumerableMap/Blockers.lean` | What the front end refuses or the closer leaves open on that contract, each on the smallest function that shows it. |
| `Examples/Stress/EnumerableMap/Model.lean` | The enumerable map as a key list with index and value functions: the operations keep the index inverse to the list and act on the mathematical map. |
| `Examples/Stress/EnumerableMap/Steps.lean` | Live elements of a word array under push, pop, delete and element writes, and continuation rules that keep what a run evaluated. |
| `Examples/Stress/EnumerableMap/Calls.lean` | Successful-call diamonds for owner transfer, removal of an absent key and read-only methods, and the checked closer limit for `at`. |
| `Examples/Stress/EnumerableMap/Counterexample.lean` | Checked execution of a later increase changing the value from the last explicit set. |
