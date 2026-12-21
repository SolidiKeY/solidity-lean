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

private theorem function_not_bytes {s : String} (hf : fnTy? s = true) :
    dynBytesTy s = false := by
  have chars : s.data.take 9 = "function(".data :=
    of_decide_eq_true ((FunctionTypeParserLaws.fnTy?_mk s.data).symm.trans hf)
  cases hb : dynBytesTy s with
  | false => rfl
  | true =>
    have names : s = "bytes" ∨ s = "string" := by
      simpa only [dynBytesTy, Bool.or_eq_true, beq_iff_eq] using hb
    rcases names with rfl | rfl <;> cases chars

/-- Exhaustive actual producer equation for every function spelling. Enum
shadowing is retained as an outcome, not excluded by an added premise. -/
theorem function_producer (C : Contract) (ps rs : List String) (ext : Bool) :
    elabTyW C (.named (fnTyStr ps rs ext)) =
      if (Semantics.lookupBy (fnTyStr ps rs ext) C.enums).isSome then
        .ok (.uint, enumRows)
      else .ok (.uint, [("#" ++ fnTyStr ps rs ext, 0)]) := by
  have hf := FunctionTypeParserLaws.fnTy?_fnTyStr ps rs ext
  rw [elabTyW, function_not_bytes hf]
  simp only [Bool.false_eq_true, if_false]
  split
  · rfl
  · rw [FunctionTypeDecode.valueRows_fn hf]
    rfl

end Solidity.Correctness.Lowering.Total.Decode.CaptureComponents.Function
