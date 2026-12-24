| Module | Purpose |
| --- | --- |
| `Correctness/Lowering/Sim/SessionLiftV4/FromElabTotal.lean` | `not_names`, `not_inFragment`: no elaborated program meets `Compilation.Names`, because `Source.progOf` gives undeclared functions bodies (`undeclared_srcFun`). So `sessionLiftV3_vacuous` and `sessionLiftV4DiagramV4_vacuous` hold without content; they are not a proof that lowering refines the session. |
