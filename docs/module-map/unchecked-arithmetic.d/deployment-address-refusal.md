| Module | Purpose |
| --- | --- |
| `Correctness/Lowering/Sim/SessionLiftV4/AddressRefusal.lean` | `run_events_head`: a fresh intrinsic session leads with its deployment event at `F.createAddress` or none. `lift_refused_head`, `lift_refused_address`: for every diagram and compilation, `Lift` fails at a ready horizon where the Source deployment shows `P.fixed`'s address and `F` produces another. `ready_of_hashed_nil`. Why `SessionLiftV2` fixes `F := P.fixed`. |
| `Correctness/Lowering/Sim/SessionLiftV4/HashFree.lean` | `run_frames_nil`: no constructor and no entry program runs no frame. `silent` compilation: `silent_names`, `silent_accepted`, `silent_ready`, `silent_events_head` (a reverted deployment). |
| `Correctness/Lowering/Sim/SessionLiftV4/SilentV2.lean` | `liftV2_refused_silent`: `LiftV2` refuses the silent compilation for every diagram in a `ToDeployed` environment once the Source deployment succeeds, so `SessionLiftV2` is not trivially met. |
| `Examples/Lowering/Sim/SessionLiftV4/Refusal.lean` | `#guard`s that `spin`'s Source deployment succeeds at its own address; both refusals applied to `diagramV4` on `spin`. |
| `Goals/LoweringSessionV2.lean` | The additive `SessionLiftV2` (`F := P.fixed`, `SessionEnv.ToDeployed` environments) and goal `loweringBySimulationV4` (H11598); v1 unchanged. |
| `Examples/Goals/LoweringSessionV2.lean` | `loweringBySimulationV4` status pin, statement shape by `rfl`, v2 behaviours differ only in `Allowed`, non-vacuity via `liftV2_refused_silent`. |
