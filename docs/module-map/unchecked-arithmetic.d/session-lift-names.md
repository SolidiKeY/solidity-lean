| Module | Purpose |
| --- | --- |
| `Correctness/Lowering/Sim/SessionLiftV4/FromElabTotal.lean` | `not_names`, `not_inFragment`: no program that `Source.elaborate` returns meets `Compilation.Names`, because `Source.progOf` gives an empty function of any name a body, declared or not (`empty_srcFun`). |
