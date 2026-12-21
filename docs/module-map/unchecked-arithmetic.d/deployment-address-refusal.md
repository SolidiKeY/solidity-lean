| Module | Purpose |
| --- | --- |
| `Examples/Lowering/Sim/SessionLiftV4/Refusal.lean` | `#guard`s that `spin`'s Source deployment succeeds at its own address; both refusals applied to `diagramV4` on `spin`. |
| `Goals/LoweringSessionV2.lean` | The additive `SessionLiftV2` (`F := P.fixed`, `SessionEnv.ToDeployed` environments) and goal `loweringBySimulationV4` (H11598); v1 unchanged. |
| `Examples/Goals/LoweringSessionV2.lean` | `loweringBySimulationV4` status pin, statement shape by `rfl`, v2 behaviours differ only in `Allowed`, non-vacuity via `liftV2_refused_silent`. |
