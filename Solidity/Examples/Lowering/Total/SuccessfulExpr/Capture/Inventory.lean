import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.SelfConversion
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameTotal
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ReferenceElement
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NominalErasure
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.UdvtInferV2
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.StorageLookup
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.MemoryLookup
/-!
Declaration inventory of the Capture family (`captureExpr`), by what each headline theorem
takes as a premise. It records proof status only: it proves nothing, releases no consumer, and
a listed name that stops existing breaks this file once the generated roots include it.

**Run-derived**: the hypotheses are the successful run (or none), a syntactic shape of the
expression, the input `RetainedContext` and the `ErasedWitness`/`RetainedRows` of the *input*
binding. A conclusion may be a Source refusal or a both-verdict disjunction.

**Selection-conditional**: additionally a premise about the input binding or its Source
declaration: the intrinsically selected slot (`lookupTy`), the raw lookup, a prefix miss, a
marker classification, a map-free flag, or the Source `lookupPath` of a nominal type.

**Child-conditional**: child synthesis (`synth`), Source child inference (`ExprX`,
`Typed.infer`, `inferTy`) or the output rows are premises; composition lemmas for a caller.

**Unfinished** (no theorem in this family):
* Source child inference from `synth` success for an arbitrary expression. Names, literals,
  rational trees and `x[0]` have it under the classes above; member access, mapping and
  non-literal indexing, calls, operators and UDVT `wrap`/`unwrap` need the child facts from the
  other SuccessfulExpr families. Capture keeps its import boundary: that composition
  is a consumer's obligation, still open, and the child-conditional lemmas are its interface.
* A name that resolves outside the locals has its producer outcome only
  (`capture_unbound_name`: kept, which covers a state reference and an unguarded fresh
  spelling; or a primitive state variable's read or a function tag in a checked `se` slot).
  Source inference of an unbound name resolving to one declaration with a variable type is
  `RetainedContext.infer_state`; relating its type to the model's `rootType` is open. Source
  refuses a name resolving to declarations without one variable type, such as a function
  (`RetainedContext.infer_decls_none`, `function_varTy_none`), so the function-tag branch has
  no Source counterpart. Source likewise refuses a member `E.A` of such a name, which covers an
  enum member (`RetainedContext.infer_member_decls_none`); the model captures an enum member into a
  fresh `uint` slot holding its position (`capture_enum_member`), with no Source counterpart. The function-tag case has a run
  control only (`f` read into a fresh slot).
* `capture_name_total` removes the selection premises for a selected reference and for a
  scalar selected under its own spelling. Its residual classes keep only `Outcome`: a distinct
  spelling with the same parsed name, and a non-value (`old`, `oldNet`, `kint`) binding.
* The `ErasedWitness` and `RetainedRows` of the initial context are inputs, not derived from a
  decoded declaration list.
* Rational initializers (`capture_rational_initializer`): a fresh capture of a folded binary
  operation denotes its quotient in every state; one that negates a compound (`-(e)`, `e` not
  a numeral) denotes it or reverts, and the revert is real when negating the `int256`
  minimum (whether a Source program reaches that capture is not established). The
  quotient matches the Source rational only where Source infers it. A literal initializer
  (`n`, `-n`) is passed through as written and evaluated only by its consumer: any later
  successful synthesis of it denotes the quotient (`capture_rational_kept`); the kept branch
  occurs for literals only (`capture_rational_kept_literal`).
* A reference declared at a type or location other than its initializer's own has only the
  child-conditional outcomes with both guards as premises; no run derives them.
* A primitive array element at any index, including a function-typed one, has its retained
  context (`capture_scalar_index_context`, rows by `retainedRows_scalar_index_at`), also under a
  fixed-length head (`capture_fixed_scalar_index_context`); Source inference of the index is not
  treated.
* Tuple preparation beyond `hoistArgsWith` with the identity callback on two components whose
  first is not a name (`hoist_pair_capture_eq`, `hoist_pair_capture_run`; `(x[k], b)` over a
  primitive array head in `hoist_scalar_index_pair_context`, over a fixed-length one in
  `hoist_fixed_scalar_index_pair_context`); a first component that is a name is reduced to a pass-through
  or a `captureExpr` of the name (`hoist_name_pair_eq`), whose retained context is not composed
  here; longer tuples, other callbacks, and Source inference of an arbitrary second component;
  function-typed components beyond a supplied witness; `x[0]` is the literal index zero of a
  named dynamic array with a scalar or witnessed reference element, or of a fixed-length array
  with a dynamic-array element; other fixed-length heads have only the any-index theorems
  (`capture_fixed_index_context`, `capture_fixed_scalar_index_context`).
* Nonempty integer/Boolean metadata: a plain witness retains any rows without the observed
  markers or a function row (`ScalarKind.retainedRows_plain`, `ScalarKind.retainedBinding_plain`),
  which discharges the `rows` premise of `scalar_retained_context_outcome` for such shapes
  (`plain_retained_context_outcome`; child synthesis and inference stay premises). The
  `ScalarContext`-based outcomes (`integer_outcome`, `scalar_context_outcome`,
  `scalar_conversion_context_outcome`, `capture_scalar_name_conversion`, the lookup conversions)
  still take empty metadata (`scalarShape = []`, `childMarkers` or `markers`).
* Reference assignment is a refusal boundary: `captureExpr` never succeeds on `=` or an
  operator assignment (`capture_assign_refused`). Noncanonical reference metadata on heads
  other than names and `x[0]` (members, mapping or non-literal indices, calls, conditionals)
  keeps its output rows as a premise, except a reference-array element at any index
  (`capture_reference_index_context`, `capture_mem_reference_index_context`) and a storage
  mapping value at any key (`capture_mapping_index_context`; `bytes`/`string` keys in
  `capture_hashed_mapping_index_context`; a primitive value in
  `capture_mapping_scalar_index_context` and `capture_hashed_mapping_scalar_index_context`):
  retained context, kept or fresh, and never kept for an index or member head
  (`element_capture_emits`). A fixed-length head at any in-bounds index
  (`capture_fixed_index_context`, `capture_mem_fixed_index_context`) has the same. The following
  are only child-conditional, since the member's witness and its rows in a contract table are
  premises and Source member typing is not derived: a struct member of reference type
  (`capture_struct_member_context`, `capture_mem_struct_member_context`, rows from
  `structWidths`), an element `m[k]` of a state variable (`capture_state_index_context`, rows from
  the contract's `widths`; a primitive element in `capture_state_scalar_index_context`), a
  reference-typed member `s.f` of a state struct
  (`capture_state_member_context`), and a member of primitive type, storage or memory
  (`capture_struct_scalar_member_context`, and of a state struct in
  `capture_state_scalar_member_context`; its width is derived from `structWidths`, its output
  rows are a premise).
* Contract, interface and UDVT names: a retained slot at such a type has the erased primitive
  and width (`RetainedBinding.contract_exact`, `RetainedBinding.udvt_exact`), so a name of such a
  type captures at any depth with no incompatible case (`capture_contract_name`,
  `capture_udvt_name`). The UDVT width is the model's of some elementary type; that it is the
  declared underlying type's is not derived (the binding's Source context is not the caller's).
  Non-name nominal heads (`address(c)`, `K(a)`, call results) have no theorem.
* UDVT `T.wrap(a)` and `T.unwrap(a)`: v1's refusal is derived where `T` resolves to the UDVT
  declaration (`conversion_v1_refused`, `capture_wrap_resolved`, `capture_unwrap_resolved`); the
  spelling `ExprX`, the v2 type and the operand's synthesis stay premises.
* `Solidity.Goals.lowerLoopsCorrect` is not stated or proved by this family.
-/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Inventory
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
/-! Run-derived: every run, literal and rational passthrough, scalar heads, `x[0]`, names. -/
#check @captureExpr_success
#check @capture_literal_eq
#check @capture_bool_eq
#check @capture_num_source
#check @capture_neg_num_source
#check @capture_rational_source
#check @capture_rational_correspondence
#check @rational_synth_denotes
#check @capture_rational_initializer
#check @capture_rational_kept
#check @capture_rational_kept_literal
#check @value_capture_emits
#check @capture_enum_member
#check @capture_scalar_head_retained
#check @capture_scalar_conditional_eq
#check @capture_tuple_refused
#check @capture_nested_array_accepted
#check @capture_mem_nested_array_accepted
#check @capture_fixed_nested_accepted
#check @capture_mem_fixed_nested_accepted
#check @capture_scalar_array_accepted
#check @capture_scalar_index_context
#check @retainedRows_scalar_index_at
#check @capture_fixed_scalar_index_context
#check @ErasedWitness.reference_root_absent
#check @capture_reference_element_accepted
#check @capture_mem_reference_element_accepted
#check @capture_reference_index_context
#check @capture_mem_reference_index_context
#check @capture_mapping_index_context
#check @capture_hashed_mapping_index_context
#check @capture_mapping_scalar_index_context
#check @capture_hashed_mapping_scalar_index_context
#check @RetainedRows.mapping_under
#check @capture_fixed_index_context
#check @capture_mem_fixed_index_context
#check @element_capture_emits
#check @name_selection_cases
#check @capture_name_total
#check @synth_unbound_name
#check @capture_unbound_name
#check @RetainedContext.infer_state
#check @RetainedContext.infer_decls_none
#check @RetainedContext.infer_member_decls_none
#check @function_varTy_none
#check @capture_assign_refused
/-! Selection-conditional: names at depth, references, nominal heads. -/
#check @capture_fresh_name_kept
#check @capture_scalar_name_retained
#check @capture_scalar_name_conversion
#check @capture_scalar_lookup_conversion
#check @capture_scalar_initializer_conversion
#check @capture_reference_selected_context
#check @storage_prefix_correspondence
#check @capture_memory_prefix
#check @capture_mem_selected_mapping_eq
#check @capture_contract_head_context
#check @RetainedBinding.contract_exact
#check @RetainedBinding.udvt_exact
#check @capture_contract_name
#check @capture_udvt_name
#check @capture_udvt_head_context
#check @capture_udvt_conditional
#check @capture_erased_name
/-! Child-conditional: synthesis, Source child inference or output rows are premises. -/
#check @ScalarKind.retainedRows_plain
#check @ScalarKind.retainedBinding_plain
#check @plain_retained_context_outcome
#check @capture_guarded_value_success
#check @capture_guarded_scalar_success
#check @scalar_retained_context_outcome
#check @storage_retained_context_outcome
#check @memory_retained_context_outcome
#check @storage_self_context_outcome
#check @memory_self_context_outcome
#check @scalar_conversion_context_outcome
#check @enum_context_outcome
#check @function_context_outcome
#check @capture_erased_scalar
#check @capture_wrap_v2
#check @capture_unwrap_v2
#check @conversion_v1_refused
#check @capture_wrap_resolved
#check @capture_unwrap_resolved
#check @capture_struct_scalar_member_context
#check @capture_struct_member_context
#check @capture_mem_struct_member_context
#check @capture_state_index_context
#check @capture_state_scalar_index_context
#check @capture_state_scalar_member_context
#check @capture_state_member_context
/-! Adjacent: `hoistArgsWith` with the identity callback, not a `captureExpr` run. -/
#check @hoist_scalar_array_tuple_context
#check @hoist_pair_capture_eq
#check @hoist_pair_capture_run
#check @hoist_scalar_index_pair_context
#check @hoist_fixed_scalar_index_pair_context
#check @hoist_name_pair_eq
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Inventory
