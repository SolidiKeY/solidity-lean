# External-return admission V2: existing ABI routing

| Module | Exports and limits |
| --- | --- |
| `Solidity/Syntax/Elab/ExternalReturnAdmissionV2.lean` | `withPreparedInputsV2`, `program_memoryV2`, `program_functionTupleV2`: exact equations for the existing ABI producer prefix and wrapper branches. |
| `Solidity/Examples/ElabTotal/ExternalReturnAdmissionV2.lean` | `memory_only_route`, `function_only_route`, `overlapping_selectors`, `overlapping_memory_precedence`, `probe_bypasses_wrappers`, `constructor_bypasses_wrappers`, `selected_overrides_refused`: kernel controls, supplemented by executed actual-program refusal checks. |

`withPreparedInputsV2` specifies the existing input prefix with a continuation.
It invokes the original private type-expression helper through the repository's
private-name reference pattern; it does not duplicate that decoder or emit a
replacement program. It retains invalid-byte and reserved-name checks, parameter
types, decoding, storage-parameter refusal, parameter order and exact errors.

`program_memoryV2` unfolds `Tools.Upstream.ABI.program` under its actual Boolean
memory selector: neither probe nor constructor, more than one return, and at
least one reference return. It does not exclude function markers, so the same
law gives memory precedence when both selectors hold.
`program_functionTupleV2` additionally requires the actual memory selector to be
false and the actual function selector to be true. Both conclusions call the
unchanged `entryProgParts` and retain the function-table override, wrapper scope
selection and all subsequent errors. The supplied `d` governs preparation and
selection; callee lookup still uses `C` and `f`. Authentication of that callee
against `d` remains unproved.
Neither theorem assumes an emitted-program equality, checker success or admission.
Return order and nominal metadata remain those of the original declaration.

The controls distinguish plans by equalities to the actual memory/functionTuple
calls, not by their shared refusal text. A supplied prepared-function table is
refused by the existing encoded-entry guard. Probe and constructor controls
bypass both wrappers; constructor observation retains declaration order. The
existing arbitrary-declaration invalid-calldata theorems are retained alongside
an executed overlapping-condition invalid-byte control.

Retained exports include `returnType_functionV2`, `returnType_fallbackV2`,
`serialize_runV2`, `produced_execution_transportV2` and
`produced_value_transportV2`. The direct and typed-local
`echo(function(uint8) external pure returns(uint8))` controls still record
`incompatibleABItype` refusals. Refusal is never admission.

These laws describe existing ABI construction only. The source-return semantic
contract remains unresolved. Separate producer planning does not approve that
contract or authorize producer-interface changes. Source-return-to-ABI correspondence,
authenticated public-entry linkage, declaration correctness, both PassCorrect
directions, all required aggregate/function/tuple/width admission and coverage,
native ABI/compiler/assembled-byte/external-EVM validation and parent acceptance
remain owed. Aggregate coverage includes bytes, string, fixed/dynamic arrays,
bytes arrays, structs with dynamic fields, nested arrays and struct arrays.
The original `differentialAgreement` goal declaration is unchanged and remains
Unstated. This bounded checkpoint neither closes that goal nor approves any
producer-interface change; those changes require substantive normal-lane review.
