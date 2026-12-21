import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters

/-! Kernel controls for actual capture branch selection and interval endpoints. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.NameSelection
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

private def C : Contract := { vars := [] }
private def ec : ECtx := [("se01", .val .uint 8 [])]

/-- Boolean passthrough preserves arbitrary locals and a nonzero counter. -/
example : captureExpr C (.bool true) { funs := [] } (ec, 7) {} =
    .ok ((([], .bool true), (ec, 7)), {}) := capture_bool_eq C true _ _ _ _

/-- Numeric syntax bypasses synthesis even outside a machine word's range. -/
example : captureExpr C (.num (2^300)) { funs := [] } (ec, 7) {} =
    .ok ((([], .num (2^300)), (ec, 7)), {}) :=
  capture_literal_eq C _ rfl _ _ _ _

/-- The upper interval endpoint is excluded, preserving noncanonical raw spelling. -/
example : captureExpr C (.name "se01") { funs := [], inlined := [(0, 1)] } (ec, 7) {} =
    .ok ((([], .name "se01"), (ec, 7)), {}) :=
  capture_fresh_name_kept C "se01" "se" 1 _ _ _ _ rfl rfl

/-- A name below the lower endpoint passes through. -/
example : captureExpr C (.name "se01") { funs := [], inlined := [(2, 4)] } (ec, 7) {} =
    .ok ((([], .name "se01"), (ec, 7)), {}) :=
  capture_fresh_name_kept C "se01" "se" 1 _ _ _ _ rfl rfl

/-- An empty interval guards no name, including its endpoint. -/
example : captureExpr C (.name "se01") { funs := [], inlined := [(1, 1)] } (ec, 7) {} =
    .ok ((([], .name "se01"), (ec, 7)), {}) :=
  capture_fresh_name_kept C "se01" "se" 1 _ _ _ _ rfl rfl

/-- Mutable-name membership uses raw strings, not parsed-name equivalence. -/
example : captureExpr C (.name "se01")
    { funs := [], mutableFreshNames := ["se1"] } (ec, 7) {} =
    .ok ((([], .name "se01"), (ec, 7)), {}) :=
  capture_fresh_name_kept C "se01" "se" 1 _ _ _ _ rfl rfl

/-- The inclusive lower endpoint forces scalar allocation with complete state threading. -/
example : captureExpr C (.name "se01") { funs := [], inlined := [(1, 2)] } (ec, 7) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 7)
      (some (.simple (.local .here))))], .name "se7"),
      (("se7", .val .uint 8 []) :: ec, 8)), {}) := by
  rw [capture_guarded_scalar_eq C "se01" "se" 1 _ ec 7 {} .uint
    (.simple (.local .here)) rfl rfl (by rw [synth]; rfl)]
  rfl

/-- Exact raw mutable membership forces the same scalar recapture. -/
private theorem mutable_capture : captureExpr C (.name "se01")
    { funs := [], mutableFreshNames := ["se01"] } (ec, 7) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 7)
      (some (.simple (.local .here))))], .name "se7"),
      (("se7", .val .uint 8 []) :: ec, 8)), {}) := by
  rw [capture_guarded_scalar_eq C "se01" "se" 1 _ ec 7 {} .uint
    (.simple (.local .here)) rfl rfl (by rw [synth]; rfl)]
  rfl

/-- A raw root collision disables passthrough even when a scalar local shadows it. -/
example : let D : Contract := { vars := [("se01", .prim .uint)] }
    captureExpr D (.name "se01") { funs := [] } (ec, 7) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 7)
      (some (.simple (.local .here))))], .name "se7"),
      (("se7", .val .uint 8 []) :: ec, 8)), {}) := by
  dsimp only
  rw [capture_guarded_scalar_eq _ "se01" "se" 1 _ ec 7 {} .uint
    (.simple (.local .here)) rfl rfl (by rw [synth]; rfl)]
  rfl

/-- A generated-name collision is a real refusal, not successful counter advancement. -/
example : let locals : ECtx := ("se7", .val .bool 256 []) :: ec
    captureExpr C (.name "se01")
      { funs := [], mutableFreshNames := ["se01"] } (locals, 7) {} =
      .error "se7 is already declared, or names a state variable" := by
  dsimp only
  rw [capture_guarded_scalar_eq C "se01" "se" 1 _ (("se7", .val .bool 256 []) :: ec) 7 {} .uint
    (.simple (.local (.there .here))) rfl rfl (by rw [synth]; rfl)]
  rfl

/-- A guard forces synthesis but a storage-reference name still passes through. -/
example : let locals : ECtx := [("sp01", .alias (.array .uint) [])]
    captureExpr C (.name "sp01")
      { funs := [], mutableFreshNames := ["sp01"] } (locals, 7) {} =
      .ok ((([], .name "sp01"), (locals, 7)), {}) :=
  capture_alias_head C "sp01" (.array .uint) [] [] _ 7 {}

private def rootC : Contract := { vars := [("se01", .prim .uint)] }

/-- An unshadowed primitive root is loaded and recaptured, not restricted to a local value. -/
example : captureExpr rootC (.name "se01") { funs := [] } ([], 7) {} =
    .ok ((([.of [] (.declLocal .uint (.fresh "se" 7)
      (some (.read (.root "se01" rfl))))], .name "se7"),
      ([("se7", .val .uint 256 [])], 8)), {}) := by
  rw [capture_guarded_value_eq rootC "se01" "se" 1 _ [] 7 {} .uint
    (.read (.root "se01" rfl)) (.path (.prim .uint) (.loc (.root "se01" rfl)))
    rfl rfl (by rw [synth]; rfl) rfl]
  rfl

/-- The state corollary classifies the computed capture and its generated spelling. -/
example : Var.ofName "se7" = .fresh "se" 7 ∧
    Outcome C (.name "se01") ec 7
      ([.of ec.toNCtx (.declLocal .uint (.fresh "se" 7)
        (some (.simple (.local .here))))], .name "se7")
      (("se7", .val .uint 8 []) :: ec) 8 := by
  have result := capture_guarded_scalar_success C "se01" "se" 1
    { funs := [], mutableFreshNames := ["se01"] } ec 7 {} .uint
    (.simple (.local .here)) rfl rfl (by rw [synth]; rfl) mutable_capture
  exact ⟨result.2.1, result.2.2.2.2.2⟩

/-- Allocation preserves arbitrary memo while advancing the concrete counter once. -/
example (memo : CallMemo) : freshCapture "se" { funs := [] } (ec, 7) memo =
    .ok ((Var.fresh "se" 7, (ec, 8)), memo) :=
  freshCapture_state_eq "se" _ ec 7 memo

/-- Guarding a missing raw fresh name exposes its actual synthesis refusal. -/
example : captureExpr C (.name "se01")
    { funs := [], mutableFreshNames := ["se01"] } ([], 7) {} =
    .error "unknown name se01" :=
  capture_guarded_error_eq C "se01" "se" 1 _ [] 7 {} _ rfl rfl
    (by rw [synth]; rfl)

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.NameSelection
