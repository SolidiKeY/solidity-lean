import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Conditional

/-! Conditional allocation and distinct nominal identity refusal controls. -/

namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Conditional
open Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def ec : ECtx := [("se7", .val .uint 8 [("extra", 9)])]
private def e : RawExpr := .ternary (.bool false) (.name "se7") (.name "se7")

theorem actual_capture :
    captureExpr C e { funs := [] } (ec, 1) {} =
      .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 1)
        (some (.ternary (.simple (.bool false)) (.simple (.local .here))
          (.simple (.local .here)))))], .name "se1"),
        ([("se1", .val .uint 8 []), ("se7", .val .uint 8 [("extra", 9)])], 2)), {}) :=
by
  unfold e ec
  rw [capture_scalar_conditional_eq]
  rfl

private def S : Source.Ctx :=
  { env := ⟨[⟨.udvt, "W", none, true, .udvt "W" (.int false 8 (by decide))⟩,
      ⟨.udvt, "V", none, true, .udvt "V" (.int false 8 (by decide))⟩]⟩,
    scope := none, locals := [] }

theorem actual_declaration :
    ∃ sd, StmtD.inferSimple S (k := .body) [("se7", .udvt ⟨none, "W"⟩)]
      (.declVar (.varDecl (.userType ⟨"W", []⟩) none "se1")
        (.some (.cond (.lit (.bool false)) (.ident "se7") (.ident "se7")))) =
      some ⟨[("se1", .udvt ⟨none, "W"⟩), ("se7", .udvt ⟨none, "W"⟩)], sd⟩ :=
  infer_udvt_cond_decl S [] "se7" "se1" false ⟨"W", []⟩ "W" none true
    (.int false 8 (by decide)) rfl

theorem distinct_identity_refused :
    StmtD.inferSimple S (k := .body) [("se7", .udvt ⟨none, "V"⟩)]
      (.declVar (.varDecl (.userType ⟨"W", []⟩) none "se1")
        (.some (.cond (.lit (.bool false)) (.ident "se7") (.ident "se7")))) = none :=
  udvt_cond_distinct_refused S [] "se7" "se1" false ⟨none, "V"⟩
    ⟨"W", []⟩ "W" none true (.int false 8 (by decide)) rfl rfl

private theorem actual_binding (rows : List (String × Nat))
    (aligned : RetainedRows (.prim .uint) [("", 8)] (("", 8) :: rows)) :
    RetainedBinding (.val .uint 8 rows) (.udvt ⟨none, "W"⟩) := by
  have raw : elabTyW C (.named "uint8") = .ok (.prim .uint, [("", 8)]) :=
    scalar_atom_elab C (.integer false 8 (by decide))
      (.integer false 8 (by decide)) rfl
  exact .scalar C S (.udvt ⟨"W", []⟩ "W" none true rfl
    (.integer false 8 (by decide)) (.integer false 8 (by decide)) raw) aligned

theorem actual_context :
    RetainedContext [("se1", .val .uint 8 []), ("se7", .val .uint 8 [("extra", 9)])]
      [("se1", .udvt ⟨none, "W"⟩), ("se7", .udvt ⟨none, "W"⟩)] :=
  .cons "se1" (actual_binding [] (by decide))
    (.cons "se7" (actual_binding [("extra", 9)] (by decide)) .nil)

theorem actual_fresh_read :
    ∃ d, Typed.infer (S.at [("se1", .udvt ⟨none, "W"⟩), ("se7", .udvt ⟨none, "W"⟩)])
      (.ident "se1") = some ⟨.udvt ⟨none, "W"⟩, d⟩ :=
  infer_capture S [("se7", .udvt ⟨none, "W"⟩)] "se1" (.udvt ⟨none, "W"⟩) 1

theorem composed_correspondence (T : Tables)
    (R : Solidity.Correctness.Lowering.Total.CallSpellExt.Registry) :
    let τ := STy.udvt ⟨none, "W"⟩
    let locals := [("se1", .val .uint 8 []), ("se7", .val .uint 8 [("extra", 9)])]
    RetainedContext locals [("se1", τ), ("se7", τ)] ∧
    (∃ sd, StmtD.inferSimple S (k := .body) [("se7", τ)]
      (.declVar (.varDecl (.userType ⟨"W", []⟩) none "se1")
        (.some (.cond (.lit (.bool false)) (.ident "se7") (.ident "se7")))) =
        some ⟨[("se1", τ), ("se7", τ)], sd⟩) ∧
    ∃ d, Typed.infer (S.at [("se1", τ), ("se7", τ)]) (.ident "se1") = some ⟨τ, d⟩ := by
  have h := capture_udvt_conditional C S [] T R ⟨"W", []⟩ "W" none true
    (.int false 8 (by decide)) rfl "se7" false .uint 8 [("extra", 9)] [] actual_capture
  rcases h with ⟨_, _, _, _, _, _, _, context, declaration, read⟩
  exact ⟨context (actual_binding [("extra", 9)] (by decide)) .nil, declaration, read⟩

theorem actual_freshness_refusal :
    captureExpr ({ vars := [("se1", .prim .uint)] } : Contract) e
      { funs := [] } (ec, 1) {} =
      .error "se1 is already declared, or names a state variable" :=
by
  unfold e ec
  rw [capture_scalar_conditional_eq]
  rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Conditional
