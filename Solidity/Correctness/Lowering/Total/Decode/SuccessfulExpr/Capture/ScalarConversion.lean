import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base

/-! Elementary scalar declarations retain the actual initializer-conversion outcome. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)

/-- Actual Source child inference yields either conversion refusal or the selected scalar declaration. -/
theorem ScalarKind.decl_conversion_outcome (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × STy)) (x : String) {a : Syn .expr} {σ : STy}
    {d : Typed (S.at L) a σ} (child : Typed.infer (S.at L) a = some ⟨σ, d⟩) :
    (σ.implicit S.isBase S.mapFree k.ty = false ∧
      Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none x) (.some a)) = none) ∨
    (σ.implicit S.isBase S.mapFree k.ty = true ∧
      ∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none x) (.some a)) =
          some ⟨(x, k.ty) :: L, sd⟩) := by
  cases conversion : σ.implicit S.isBase S.mapFree k.ty with
  | false =>
    have location : Source.locOK k.ty none true = true := by
      cases k with
      | address payable => cases payable <;> rfl
      | _ => rfl
    exact .inl ⟨rfl, infer_declInit_conversion_refused S L x rfl location child conversion⟩
  | true => exact .inr ⟨rfl, k.infer_decl_conversion S L x child conversion⟩
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
