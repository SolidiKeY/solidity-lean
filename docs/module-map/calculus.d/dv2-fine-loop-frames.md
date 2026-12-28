| `Calculus/LoopFrames/Kept.lean` | `Val.kept`: a computed check that a value reads nothing in a frame of locations or in the listed locals. `keptFact` keeps such a condition in every state the frame allows; `head_step` keeps a turn of an admitted body in its frame. |
| `Calculus/LoopFrames/Rule.lean` | The box and diamond loop invariant rules over a frame of locations, `loopFrameBox` and `loopFrameDiamond`, sound; their turn is that of the root rules. |
| `Calculus/LoopFrames/KeptRule.lean` | The two rules with a kept fact, their premises formulas of the calculus over the root anonymisation; for a frame with memory locations, a turn shown in every state where the fact holds. |
| `Calculus/LoopFrames/Tactic.lean` | `core_loop_frame F K` and `core_loop_frame_mem F K ns`: the loop at the head of a goal by the rules with a kept fact. |
| `Calculus/LoopFrames/Witness.lean` | What holds of the loops `Solidity.Goals.fineLoopFrames` names: kept facts past them, a root premise that fails, and an unsound frame that is refused. |
| `Calculus/LoopFrames/Sound.lean` | The proof of `Solidity.Goals.fineLoopFrames`. |
| `Calculus/LoopFrames/Print.lean` | Printers of frames (`LoopFrame.show`) and of the rules' premises in `dl{ … }`. |
