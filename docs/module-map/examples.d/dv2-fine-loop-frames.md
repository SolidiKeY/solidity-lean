| `Examples/LoopFrames/Kept.lean` | Facts that frames of a mapping's entries, an aliased member and a memory array keep or refuse, and two facts carried past one turn of a loop. |
| `Examples/LoopFrames/Rules.lean` | What the premise of each rule gives for the `bank.balances` loop, and the root rules' premises for the same loop. |
| `Examples/LoopFrames/Aliases.lean` | `accounts[*].balance` keeps every `accounts[k].nonce` past a write through an alias; the frames that miss an aliased write are refused. |
| `Examples/LoopFrames/Siblings.lean` | The `bank.balances` loop keeps `bank.total`, box and diamond, with an invariant silent about it. |
| `Examples/LoopFrames/Memory.lean` | The loop over the memory array `xs` keeps a member of another object; an element of `ys`, which may be `xs`, is not kept. |
| `Examples/LoopFrames/Printing.lean` | How the frames and the premises of both rules print. |
