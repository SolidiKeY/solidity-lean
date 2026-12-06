import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base

/-! Function component producer obstruction. The enum-priority branch of the
frozen producer is observable even when Source accepts the function syntax.
This does not discharge the parent capture correspondence obligation. -/
namespace Solidity.Correctness.Lowering.Total.Decode.CaptureComponents.Function

/-- The actual producer gives enum metadata priority over a named function's
marker. No correspondence or decoder-success premise is used. -/
theorem enum_priority (C : Contract) (s : String)
    (bytes : dynBytesTy s = false)
    (enumeration : (Semantics.lookupBy s C.enums).isSome = true) :
    elabTyW C (.named s) = .ok (.uint, enumRows) := by
  simp only [elabTyW, bytes, Bool.false_eq_true, if_false, enumeration, if_true]
  rfl

end Solidity.Correctness.Lowering.Total.Decode.CaptureComponents.Function
