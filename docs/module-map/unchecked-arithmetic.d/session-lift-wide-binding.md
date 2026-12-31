| Module | Purpose |
| --- | --- |
| `Correctness/Lowering/Sim/SessionLiftV4/WideBinding.lean` | `not_bodiesBound`: `BodiesBound diagramV4` fails for `contract C { function f() internal {} }`, whose empty body is produced in every context (`mismatch_unassociated`, `run_production`). `run_excluded`: `BodiesBoundV3` does not ask about such a run. `not_declaredLiftV3`: with names read over the program's declarations the v3 lift at `diagramV4` is false; `not_bodiesBoundV3`: `BodiesBoundV3` still fails, for every diagram. |
