| `Examples/Stress/EnumerableMap.lean` | Stress test: an owner-managed enumerable map (key array, one-based index, swap-and-pop removal), its clauses by `sol_prove`, and when its calls revert. |
| `Examples/Stress/EnumerableMap/Blockers.lean` | What the front end refuses or the closer leaves open on that contract, each on the smallest function that shows it. |
| `Examples/Stress/EnumerableMap/Model.lean` | The enumerable map as a key list with index and value functions: the operations keep the index inverse to the list and act on the mathematical map. |
| `Examples/Stress/EnumerableMap/Steps.lean` | Live elements of a word array under push, pop, delete and element writes, and continuation rules that keep what a run evaluated. |
| `Examples/Stress/EnumerableMap/Invariant.lean` | Every storage the enumerable map reaches by committed calls has distinct keys and an index inverse to the key array, and `get` returns the value last set. |
