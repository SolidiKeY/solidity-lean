import Solidity.Correctness.Lowering.Total.Decode.CaptureComponents.Function

/-! Counterexample to deriving the function marker solely from component and
Source witnesses. Contract has no identifier-validity restriction on enum keys.
The original producer obligation is left unresolved, with no added exclusion. -/
namespace Solidity.Examples.Lowering.Total.CaptureComponents.Function
open Source
open Correctness.Lowering.Total
open Decode.SuccessfulExpr.Capture

private def shadow : Contract := { vars := [], enums := [("function()", ["E"])] }
private def empty : Contract := { vars := [] }
private def S : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }

/-- `function()` has the required empty ordered component witnesses. -/
theorem components : ErasedParams shadow S [] .nil ∧ ErasedParams shadow S [] .nil :=
  ⟨.nil, .nil⟩

/-- Source accepts `function()` at each data location without a resolution premise. -/
theorem source_accepts (loc : DataLoc) :
    (Syn.fnType .nil none none .nil).ty S.env S.scope loc =
      some (.fn false [] [] none) := by rfl

/-- The function parser accepts exactly the same signature. -/
theorem signature_reads : fnParts? (fnTyStr [] [] false) = some ([], [], false) := by
  exact FunctionTypeParserLaws.fnParts?_fnTyStr false (by simp) (by simp)

/-- The unshadowed producer supplies the required marker. -/
theorem producer_accepts : elabTyW empty (.named (fnTyStr [] [] false)) =
    .ok (.uint, [("#function()", 0)]) := by
  have rows := FunctionTypeDecode.valueRows_fn
    (FunctionTypeParserLaws.fnTy?_fnTyStr [] [] false)
  change (match valueRows? (fnTyStr [] [] false) with
    | some (p, ws) => pure (Ty.prim p, ws)
    | none => do pure (← elabTy empty (.named (fnTyStr [] [] false)), [])) = _
  rw [rows]
  rfl

/-- The shadowed producer succeeds with enum metadata instead. -/
theorem producer_shadowed : elabTyW shadow (.named (fnTyStr [] [] false)) =
    .ok (.uint, enumRows) :=
  Decode.CaptureComponents.Function.enum_priority shadow _ rfl rfl

/-- Component witnesses and Source acceptance do not imply the requested marker. -/
theorem marker_refused : elabTyW shadow (.named (fnTyStr [] [] false)) ≠
    .ok (.uint, [("#" ++ fnTyStr [] [] false, 0)]) := by
  intro h
  have rows := Except.ok.inj (producer_shadowed.symm.trans h)
  have impossible : (1 : Nat) = 0 :=
    congrArg (fun x : Ty × List (String × Nat) => (x.2.headD ("", 0)).2) rows
  cases impossible

#print axioms components
#print axioms source_accepts
#print axioms signature_reads
#print axioms producer_accepts
#print axioms producer_shadowed
#print axioms marker_refused
end Solidity.Examples.Lowering.Total.CaptureComponents.Function
