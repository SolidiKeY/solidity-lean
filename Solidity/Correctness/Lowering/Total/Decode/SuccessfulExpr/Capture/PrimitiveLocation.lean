import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base
/-! Primitive erasure witnesses preserve Source identity across declaration locations. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
variable {C : Contract} {S : Source.Ctx}

/-- A primitive interpretation does not acquire a reference location when captured. -/
theorem TypeWitness.primitive_location {loc raw p rows t τ}
    (h : TypeWitness C S loc raw (.prim p) rows t τ) (target : Source.DataLoc) :
    TypeWitness C S target raw (.prim p) rows t τ := by
  cases h with
  | atom spelling shape child =>
    cases shape with
    | boolean => exact .atom spelling .boolean child
    | integer signed bits valid => exact .atom spelling (.integer signed bits valid) child
    | address => exact .atom spelling .address child
    | payable => exact .atom spelling .payable child
    | fixedBytes n valid => exact .atom spelling (.fixedBytes n valid) child
  | enumeration path decl lookup kind child => exact .enumeration path decl lookup kind child
  | function vis mutability params returns hp hr child =>
    exact .function vis mutability params returns hp hr child

/-- Nominal and function identities survive moving a primitive capture to a memory local. -/
theorem ErasedWitness.primitive_location {loc raw p rows t τ}
    (h : ErasedWitness C S loc raw (.prim p) rows t τ) (target : Source.DataLoc) :
    ErasedWitness C S target raw (.prim p) rows t τ := by
  cases h with
  | existing h => exact .existing (h.primitive_location target)
  | contract path decl lookup kind child => exact .contract path decl lookup kind child
  | udvt path name scope top lookup spelling shape child =>
    exact .udvt path name scope top lookup spelling shape child
  | function vis mutability params returns hp hr child =>
    exact .function vis mutability params returns hp hr child
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
