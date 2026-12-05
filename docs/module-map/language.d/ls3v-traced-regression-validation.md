
Traced-integration regression coverage (`ls3v-traced-regression-validation`;
reconciles the rescued `ls3v-traced-regression-validation-rest` remainder with
source already on master, landed at `6b9b0128d54d`; rescue head `9b41673e64ce`
on `rescue/plan-ls3v-traced-regression-valid-1203-3/ls3v-traced-regression-validation-rest`
is preserved, not merged). `E` =
`Examples/ElabTotal/CallFrameIntegrationV2.lean`, `S` =
`Syntax/Elab/CallFrameIntegrationV2.lean`; a check is named by the leading
comment above it in `E`. Index only, not a P3 acceptance claim.

Finite controls (`#guard`, concrete contracts, `FreshNames` prefixes `se/sp/ie/mv`):

| Obligation | Covering check in `E` |
|---|---|
| First shared entry records the memo start; counter 7 → 9 | `#guard` under "First entry records the start…": `st.2 == 9 && m.starts == (key, 7) :: memo.starts`, no event |
| Re-entry, caller counter dominates (20 restored) | same `#guard`, inner match: `final = ([], 20)`, `finalMemo.starts == m.starts` |
| Re-entry, body counter dominates (start 7, re-entry 8, final `([], 9)`, starts unchanged) | `#guard` under "Re-entry must retain fresh indices…": `final = ([], 9)`, `finalMemo.starts == m.starts` |
| Fresh recursive entry (event fields, frame-local memo, counter escape) | `#guard` under "A fresh recursive call retains…"; context replacement: `#guard` under "A callback may replace its local context…" |
| Missing callee refused before frame construction | `#guard` on `"missing"`: `"missing is not a function declared before this one"` (core `elabCallRetCoreTraceV2`) |
| Arity refusal | `#guard` on `[.num 1]`: `"f takes 0 arguments, not 1"` (core) |
| Wrong reused-frame context refused before callback | `#guard` under "A reused frame with the wrong intrinsic context…" |
| Checked-frame failure propagates | `#guard` under "Failure of the one eagerly checked frame…" (wrapper) |
| Reused frame is a no-op (no callback, no event, state `([], 7)`, starts unchanged) | `#guard` under "A reused frame performs no callback…"; scalar: "The corresponding reused scalar frame…" (`st.2 == 7`) |
| Parameter and return fresh names | `#guard` under "Scalar parameter and return slots…": `parameterNames == [Var.fresh "se" 7]`, `returnNames == [Var.fresh "se" 8]` |

General theorems (any callback record, no state premise):

| Obligation | Covering declaration |
|---|---|
| Erasure, wrapper | `S` `elabCallRetWithTraceV2_erase`; restated as the `example` under "The exported erasure applies…" in `E` |
| Erasure, core | `S` `elabCallRetCoreTraceV2_erase`; `example` under "Whole-core erasure…" in `E` |
| Symbolic transfer, original success → trace → enter/core/leave | last `example` in `E` (via `S` `elabCallRetWith_eq_ok_iff_traceV2`, `elabCallRetWithTraceV2_eq_ok_iff`, `elabCallRetCore_eq_ok_iff_traceV2`) |

Gaps (reported to `ls3v-p3-association-v2-rest`): the missing-callee and arity
refusals are checked on the core, not through the memo wrapper; the
reused-frame no-op does not check `memo.bodies`; the body-dominates re-entry
check does not assert the first exit counter is 9 (covered by the
first-entry check); no finite control pins a refusal through
`elabCallRetWith`'s erasure (the theorem covers it symbolically).
