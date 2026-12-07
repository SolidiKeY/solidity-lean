# External return admission V2

| Module | What it defines |
|---|---|
| `Syntax/Elab/ExternalReturnAdmissionV2.lean` | Review proposal for external aggregate/function-return transport; exact whole-run observation `runV2` and success predicate `AdmitsV2`, preserving scope, locals, counter and memo. No new public-entry admission. |
| `Examples/ElabTotal/ExternalReturnAdmissionV2.lean` | Kernel aggregate self-body refusal, type/metadata and lowering controls; executable public aggregate-binder and function-return refusals and explicit-try success. Raw-route controls do not establish retained-source replay. |

Public integration requires the existing producers: `callValueWith` reconstructs
return types with `declTyName` and refuses references; `trySelfBodyWith` requires
primitive returns; `elabStmt1With` requires primitive external arguments and return
binders. These bodies are outside this module's additive scope. The proposed
helpers cannot discharge that dependency. Ordinary direct and typed-local
function-return admission, recursive aggregate reconstruction and actual produced
program execution remain obligations. The differential-agreement anchor remains
Unstated. Neither these controls nor source-model transport replaces native ABI
campaign acceptance.
