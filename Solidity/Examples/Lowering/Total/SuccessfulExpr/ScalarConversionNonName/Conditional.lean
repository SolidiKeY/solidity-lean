import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
import Solidity.Correctness.Lowering.Total.ArgumentInference.Scalar

/-! Non-name initializers: the conditional `true ? b : b` is captured fresh and the literal
`true` passes through; `bool z = …` is accepted and `uint8 z = …` refused on both branches.
Child equations come from `ArgumentInference.inferN_cond` and `Capture.infer_capture`.
`slot_needs_binding` shows why slot agreement takes a `RetainedBinding`. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarConversionNonName.Conditional
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarConversionNonName
open Solidity.Correctness.Lowering.Total.ArgumentInference (inferN_cond)
open Source

private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def u8 : ScalarKind := .integer ⟨false, 8, by decide⟩
/-- `bool b;` in both layers. -/
private def ec : ECtx := [("b", .val .bool 256 [])]
private def source : List (String × STy) := [("b", .bool)]
private def cond : RawExpr := .ternary (.bool true) (.name "b") (.name "b")
private def condSyntax : Syn .expr := .cond (.lit (.bool true)) (.ident "b") (.ident "b")
private def decl (k : ScalarKind) (a : Syn .expr) : Syn .simple :=
  .declVar (.varDecl (.elem k.elem) none "z") (.some a)

/-- The decoder spells both initializers as the Source children used below. -/
theorem spellings : Correctness.Lowering.Total.Decode.expr cond = some condSyntax ∧
    Correctness.Lowering.Total.Decode.expr (.bool true) = some (.lit (.bool true)) :=
  ⟨rfl, rfl⟩

/-- The conditional's child equation, from the existing concrete inference lemmas. -/
theorem cond_child : ∃ d, Typed.infer (S.at source) condSyntax = some ⟨.bool, d⟩ := by
  obtain ⟨d, branch⟩ := infer_capture S [] "b" .bool 3
  exact ⟨_, inferN_cond (k := 4) (Γ := S.at source) (dc := .bool true) rfl branch branch⟩

theorem literal_child :
    ∃ d, Typed.infer (S.at source) (.lit (.bool true)) = some ⟨.bool, d⟩ := ⟨_, rfl⟩

/-- Fresh branch: the actual run allocates `bool se1 = true ? b : b`. -/
theorem cond_run : captureExpr C cond { funs := [] } (ec, 1) {} =
    .ok ((([.of ec.toNCtx (.declLocal .bool (.fresh "se" 1)
      (some (.ternary (.simple (.bool true)) (.simple (.local .here))
        (.simple (.local .here)))))], .name "se1"),
      (("se1", .val .bool 256 (scalarShape C ec cond)) :: ec, 2)), {}) := by
  exact (capture_scalar_conditional_eq C "b" true .bool 256 [] [] _ 1 {}).trans rfl

/-- Passthrough branch: the literal is kept with both state layers. -/
theorem literal_run : captureExpr C (.bool true) { funs := [] } (ec, 1) {} =
    .ok ((([], .bool true), (ec, 1)), {}) := by
  simp [captureExpr, RawExpr.isLit]; rfl

theorem cond_conversion (k : ScalarKind) :
    NonNameConversion C k S source "z" cond condSyntax .bool ec 1
      ([.of ec.toNCtx (.declLocal .bool (.fresh "se" 1)
        (some (.ternary (.simple (.bool true)) (.simple (.local .here))
          (.simple (.local .here)))))], .name "se1")
      (("se1", .val .bool 256 (scalarShape C ec cond)) :: ec) 2 := by
  obtain ⟨_, child⟩ := cond_child
  exact (capture_scalar_nonname_conversion C k S source "z" cond child cond_run).2

theorem literal_conversion (k : ScalarKind) :
    NonNameConversion C k S source "z" (.bool true) (.lit (.bool true)) .bool ec 1
      ([], .bool true) ec 1 := by
  obtain ⟨_, child⟩ := literal_child
  exact (capture_scalar_nonname_conversion C k S source "z" _ child literal_run).2

/-- The fresh run lands in the scalar branch: `bool se1 = true ? b : b` is accepted in Source. -/
theorem cond_fresh_slot : ∃ sd, StmtD.inferSimple S (k := .body) source
      (.declVar (.varDecl (.elem ScalarKind.boolean.elem) none "se1") (.some condSyntax)) =
        some ⟨("se1", .bool) :: source, sd⟩ := by
  rcases (cond_conversion .boolean).2 with ⟨bad, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, own, _, _⟩ | ⟨_, _, _, base, name, out, _⟩
  · cases bad
  · exact own .boolean rfl
  · cases out
    rcases base with rfl | rfl <;> exact absurd name (by decide)

/-- The conditional clause is dischargeable: the input binding of `b` transports to the actual
slot `se1`, which extends the context and has exactly the `bool` primitive and width 256. -/
theorem cond_slot_retained :
    RetainedContext (("se1", .val .bool 256 (scalarShape C ec cond)) :: ec)
      (("se1", .bool) :: source) ∧ PrimTy.bool = ScalarKind.boolean.prim ∧
    256 = ScalarKind.boolean.bits := by
  have input : RetainedBinding (.val .bool 256 []) .bool :=
    .existing (.scalar (.ofKind .boolean [] rfl))
  have slot := retainedBinding_scalar_conditional_head C "b" .bool 256 [] [] (.bool true) input
  rcases (cond_conversion .boolean).2 with ⟨bad, _⟩ |
    ⟨_, _, _, _, _, out, _, _, _, _, _, _, _, retained⟩ | ⟨_, _, _, base, name, out, _⟩
  · cases bad
  · cases out
    have width : widthIn C ec cond = 256 := scalar_conditional_head_width C "b" .bool 256 [] [] _
    rw [width] at retained
    obtain ⟨extend, exact⟩ := retained slot
    exact ⟨extend (.cons _ input .nil), exact .boolean rfl⟩
  · cases out
    rcases base with rfl | rfl <;> exact absurd name (by decide)

/-- The slot premise is needed: the same actual `bool` capture of `true ? b : b` with a
`uint8` child `n` (Source `uint8 n;`, unrelated to the raw initializer). `child` and the run hold,
so `NonNameConversion` holds, yet the slot's primitive is not `uint8`'s and no `RetainedBinding`
of it at `uint8` exists, so width and sign at `σ` cannot follow from `child` and the run. -/
theorem slot_needs_binding (k : ScalarKind) :
    (∃ d, Typed.infer (S.at [("n", u8.ty)]) (.ident "n") = some ⟨u8.ty, d⟩) ∧
    NonNameConversion C k S [("n", u8.ty)] "z" cond (.ident "n") u8.ty ec 1
      ([.of ec.toNCtx (.declLocal .bool (.fresh "se" 1)
        (some (.ternary (.simple (.bool true)) (.simple (.local .here))
          (.simple (.local .here)))))], .name "se1")
      (("se1", .val .bool 256 (scalarShape C ec cond)) :: ec) 2 ∧
    PrimTy.bool ≠ u8.prim ∧ ∀ rows, ¬ RetainedBinding (.val .bool 256 rows) u8.ty := by
  obtain ⟨d, child⟩ := infer_capture S [] "n" u8.ty 3
  refine ⟨⟨d, child⟩, (capture_scalar_nonname_conversion C k S _ "z" cond child cond_run).2,
    by decide, fun rows binding => ?_⟩
  cases (RetainedBinding.kind_exact u8 binding).1

/-- `bool z = true ? b : b`: accepted unchanged and over the actual capture `se1`. -/
theorem cond_accepted :
    (∃ sd, StmtD.inferSimple S (k := .body) source (decl .boolean condSyntax) =
      some ⟨("z", .bool) :: source, sd⟩) ∧
    ∃ w, w = "se1" ∧ ∃ sd, StmtD.inferSimple S (k := .body) ((w, .bool) :: source)
      (decl .boolean (.ident w)) = some ⟨("z", .bool) :: (w, .bool) :: source, sd⟩ := by
  have unchanged := (cond_conversion .boolean).1.accepted
  obtain ⟨_, _, branch⟩ := (cond_conversion .boolean).accepted C unchanged.choose_spec
  rcases branch with bad | ⟨w, out, accepted⟩
  · cases bad
  · cases out; exact ⟨unchanged, _, rfl, accepted⟩

/-- `uint8 z = true ? b : b`: refused unchanged and over the actual capture `se1`. -/
theorem cond_refused :
    StmtD.inferSimple S (k := .body) source (decl u8 condSyntax) = none ∧
    StmtD.inferSimple S (k := .body) (("se1", .bool) :: source) (decl u8 (.ident "se1")) =
      none := by
  have unchanged := (cond_conversion u8).1.refused
  obtain ⟨_, branch⟩ := (cond_conversion u8).refused C unchanged
  rcases branch with bad | ⟨w, out, refused⟩
  · cases bad
  · cases out; exact ⟨unchanged, refused⟩

/-- `bool z = true` is accepted and `uint8 z = true` refused; nothing is allocated. -/
theorem literal_boundary :
    (∃ sd, StmtD.inferSimple S (k := .body) source (decl .boolean (.lit (.bool true))) =
      some ⟨("z", .bool) :: source, sd⟩) ∧
    StmtD.inferSimple S (k := .body) source (decl u8 (.lit (.bool true))) = none :=
  ⟨(literal_conversion .boolean).1.accepted, (literal_conversion u8).1.refused⟩
end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarConversionNonName.Conditional
