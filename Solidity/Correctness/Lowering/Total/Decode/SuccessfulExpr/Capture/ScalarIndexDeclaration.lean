import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndexContext
/-! Scalar array capture connects its actual retained context to Source declaration guards. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- The selected scalar target, index child and fresh identifier are derived from actual capture. -/
theorem capture_scalar_array_declaration (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.prim p)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, if memory then .mem (.array (.prim p)) rows else
        .alias (.array (.prim p)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    let sourceLocals := (x, STy.array loc τ none) :: L
    let stmt := Syn.declVar (.varDecl t none y)
      (.some (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))))
    RetainedContext locals1 ((y, τ) :: sourceLocals) ∧
    (∃ d, Typed.infer (S.at ((y, τ) :: sourceLocals)) (.ident y) = some ⟨τ, d⟩) ∧
    ((Source.locOK τ none true = false ∧
      Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
     (Source.locOK τ none true = true ∧
      ((τ.implicit S.isBase S.mapFree τ = false ∧
        Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
       (τ.implicit S.isBase S.mapFree τ = true ∧
        ∃ d, Source.StmtD.inferSimple S (k := .body) sourceLocals stmt =
          some ⟨(y, τ) :: sourceLocals, d⟩)))) := by
  dsimp only
  refine ⟨capture_scalar_array_context C S L memory x loc hl w rows locals aligned prior run,
    infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "se" next))).nodes.length, ?_⟩
  apply array_head_zero_decl_outcome
  simp only [Source.Syn.ty, Option.getD_none, (w.primitive_location .memory).source C]
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
