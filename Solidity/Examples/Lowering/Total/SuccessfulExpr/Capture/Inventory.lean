import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.SelfConversion
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NominalErasure
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.UdvtInferV2
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.StorageLookup
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.MemoryLookup
/-!
Declaration inventory of the Capture family (`captureExpr`, `freshCapture`), by what each
headline theorem still takes as a premise. A name listed here that stops existing breaks this
file. The inventory records proof status only; it proves nothing and releases no consumer.

**Covered**: the hypotheses are the successful run, the input `RetainedContext` and, where a
type is nominal or nested, its `ErasedWitness` and `RetainedRows` for the *input* binding.
Source child inference, the slot's rows and both declaration guards are conclusions.

**Conditional**: Source child inference (`ExprX`, `Typed.infer`), child synthesis, or the
output rows are premises. These are composition lemmas for a caller that has the child facts.

**Unfinished** (no theorem in this family):
* Source child inference from `synth` success for an arbitrary expression. Only names,
  literals, rational trees, `x[0]`, the selected conditional and UDVT `wrap`/`unwrap` have it;
  member access, mapping and non-literal indexing, calls and operators rely on a callback from
  the other SuccessfulExpr families, and that composition is not assembled here.
* A name that resolves outside the locals (state variable, constant, function, enum member).
* The `ErasedWitness` and `RetainedRows` of the initial context are inputs: they are not
  derived from a decoded declaration list.
* Evaluation of a captured rational initializer against the Source rational value.
* A reference declared at a type or location other than its initializer's own: only the
  Source verdict equation is available, with no capture theorem (the producer never emits one).
* Tuple preparation beyond the two-component `(x[0], b)` shape; function-typed components
  beyond a supplied `ErasedComponents` witness; array children below depth two of `x[0]`.
* `Solidity.Goals.lowerLoopsCorrect` is not stated or proved by this family (H3366).
-/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Inventory
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

/-! Covered: every successful run, passthrough and fresh branches. -/
#check @captureExpr_success
#check @capture_literal_eq
#check @capture_bool_eq
#check @capture_num_source
#check @capture_neg_num_source
#check @capture_rational_source
#check @capture_rational_correspondence
#check @capture_fresh_name_kept
#check @capture_guarded_value_success
#check @capture_guarded_scalar_success
/-! Covered: scalar names with exact width, rows and initializer-conversion verdict. -/
#check @capture_scalar_head_retained
#check @capture_scalar_name_retained
#check @capture_scalar_name_conversion
#check @capture_scalar_lookup_conversion
#check @capture_scalar_initializer_conversion
/-! Covered: reference names, storage and memory, at any context depth. -/
#check @capture_reference_selected_context
#check @storage_prefix_correspondence
#check @capture_memory_prefix
#check @capture_mem_selected_mapping_eq
/-! Covered: `x[0]` children, with the Source declaration accepted. -/
#check @capture_nested_array_accepted
#check @capture_mem_nested_array_accepted
#check @capture_fixed_nested_accepted
#check @capture_mem_fixed_nested_accepted
#check @capture_scalar_array_accepted
/-! Covered: nominal heads, erased names, conditionals and the tuple shape. -/
#check @capture_contract_head_context
#check @capture_udvt_head_context
#check @capture_erased_name
#check @capture_scalar_conditional_eq
#check @capture_udvt_conditional
#check @hoist_scalar_array_tuple_context
#check @capture_tuple_refused
/-! Conditional: the Source child, its synthesis or the output rows are premises. -/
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
#check @ErasedComponents.function

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Inventory
