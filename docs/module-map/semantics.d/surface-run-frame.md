| Module | What it defines |
|---|---|
| `Correctness/Surface/Frame.lean` | What a surface run leaves unchanged, at a normal end and at every jump: the frame of `Prog.run_frame` for a body within a mutability (`XProg.run_frame`, `XProg.run_frame_jump`, `XProg.runTop_frame`) and the modifies set of `Prog.run_keeps` (`XProg.run_keeps`, `XProg.run_keeps_jump`, `XProg.runTop_keeps`), with the surface write sets `XProg.writesAt` and `XProg.storeAt`, the intrinsic ones on embedded programs (`surface_writesAt`, `surface_storeAt`). All in `Solidity.SurfaceFrame`; independent of the loop lowering. |
