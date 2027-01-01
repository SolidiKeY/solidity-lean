| `Examples/TotalRecursion/Functions.lean` | The recursive functions of the total recursion examples: `add`, `walk`, `down` and `step` decrease, `stay` does not. |
| `Examples/TotalRecursion/Sum.lean` | A recursive sum measured by its second argument: its contract, a strict `.ok` run and the printed obligations. |
| `Examples/TotalRecursion/Refused.lean` | A recursion that does not decrease has neither obligation, at any measure. |
| `Examples/TotalRecursion/Walk.lean` | A recursion on two counters, measured lexicographically: the second grows back when the first drops. |
| `Examples/TotalRecursion/Mutual.lean` | Two mutually recursive functions, measured `(n, 1)` and `(n, 0)`: one group, each frame using the other's contract. |
