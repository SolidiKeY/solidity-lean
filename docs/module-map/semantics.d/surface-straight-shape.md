| Module | What it defines |
|---|---|
| `Semantics/Surface/LowerCorrect/StraightShape.lean` | For `stmt`, `brk`, `cont`, `ret`, `ite` and `block` (`XLower.Straight`): when `XStmt.lower` succeeds and its exact result (`lower_ite`, `lower_block`, …), the refusals outside a loop (`lower_brk_none`, `lower_cont_none`), the runs of the lowered sequences (`set_run`, `ite_run`, `block_run`) and of the source statements (`src_ite_thn_jump`, `src_block_normal`, …), one equation per end. No relation between the two runs. |
