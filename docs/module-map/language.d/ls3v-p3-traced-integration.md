| `Syntax/Elab/CallFrameIntegrationV2.lean` | Traced call core and memo wrapper integrating lowering snapshots and checked recursive-frame events. |
| `Examples/ElabTotal/CallFrameIntegrationV2.lean` | Fresh/reused recursive-frame and failure checks for traced call integration. |

Coverage of the traced-integration obligations (declaration level, on master
source only; `S` = `Syntax/Elab/CallFrameIntegrationV2.lean`, `E` =
`Examples/ElabTotal/CallFrameIntegrationV2.lean`, `P`/`R` =
`Correctness/Lowering/Sim/Match/AssociationV2/{Provenance,Recursive}.lean`).
This is an index for the parent's acceptance, not a P3 acceptance claim.

Unconditional theorems (any callback record, no state premise):

- Whole-computation erasure, failures and both final states: `S`
  `elabCallRetCoreTraceV2_erase`, `elabCallRetWithTraceV2_erase` (equalities of
  `ElabM` computations); restated as callback-parametric `example`s in `E`.
- Original core/wrapper success iff traced success, same output and states:
  `S` `elabCallRetCore_eq_ok_iff_traceV2`, `elabCallRetWith_eq_ok_iff_traceV2`
  (event existential, possibly `none`).
- Shared-call predicate, `CallMemo.enter`, `CallMemo.leave`: the `shared` let in
  `S` `elabCallRetWithTraceV2`; decomposition `elabCallRetWithTraceV2_eq_ok_iff`;
  exact bodies `elabCallRetCoreTraceV2_integration_eq`,
  `elabCallRetWithTraceV2_integration_eq`; consumer chain is the last `example`
  in `E`.
- Actual-event provenance: `P` `core_event_input_links`,
  `core_event_header_provenance`, `wrapper_event_input_links`,
  `wrapper_event_header_provenance`, `wrapper_reused_or_constructor_no_event`,
  `core_event_occurrence`, `wrapper_event_occurrence` (premise: a traced run, not
  a supplied event header); `caller_event_input_links`, `caller_event_provenance`,
  `caller_event_occurrence` start from an original `elabCallRetWith` success.

Conditional exports (premise `hk : Solidity.Goals.elabKernelTotal`): `R`
`public_call_eq`, `public_trace_erase`, `public_success_iff_trace` (public
`elabCallRet` identified with `elabCallRetWith C (elabRec C ())`).

Concrete controls (`#guard`s in `E`, finite runs of Lean's model):

- First recursive entry: event fields, frame-local memo, counter escape.
- Local restoration: callback replacing its context (`replacingCallbacks`).
- Reused frame: no callback, no event, unchanged state; scalar fresh slots
  consumed only on first entry.
- Shared memo: first entry records the start; re-entry reuses it with both arms
  of `leave`'s counter maximum (higher caller, higher body).
- Exact early refusals: missing function, arity, wrong reused-frame context
  (callback not run); checked-frame failure propagates unchanged.

Gaps (no covering declaration here): runtime/cache validation and measurement
stay with the parent; the finite controls do not prove production event
occurrence, compiled-cache identity or external EVM behaviour; the public
identification holds only under `hk`. Historical evidence for the original P3
wording was not rechecked: UNVERIFIABLE.
