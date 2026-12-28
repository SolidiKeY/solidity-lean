| `Examples/LoopFrames/Kept.lean` | Facts that frames of a mapping's entries, an aliased member and a memory array keep or refuse, and two facts carried past one turn of a loop. |
| `Examples/LoopFrames/Rules.lean` | What the premise of each rule gives for the `bank.balances` loop, and the root rules' premises for the same loop. |
| `Examples/LoopFrames/Aliases.lean` | `accounts[*].balance` keeps every `accounts[k].nonce` past a write through an alias; the frames that miss an aliased write are refused. |
