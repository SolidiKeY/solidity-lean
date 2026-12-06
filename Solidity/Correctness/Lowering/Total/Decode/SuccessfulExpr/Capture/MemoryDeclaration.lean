import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.MemoryContext
/-! Composed memory capture, retained contexts, identifier inference and declaration guards. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- The selected Source declaration uses the actual child witness and fresh capture name.
Child inference and target resolution are derived; location and conversion remain exact guards. -/
theorem capture_mem_nested_array_declaration (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (hl : loc = .memory ∨ loc = .calldata)
    {raw model canonical t τ} (w : ErasedWitness C S loc raw model canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.array model))
      ((canonical.map fun (k,n) => ("[]" ++ k,n)).map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.array (.array model)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "mv" next)
    let childTy := STy.array loc τ none
    let sourceLocals := (x, STy.array loc childTy none) :: L
    let stmt := Syn.declVar (.varDecl (.array t .none) (some loc) y)
      (.some (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))))
    RetainedContext locals1 ((y, childTy) :: sourceLocals) ∧
    (∃ d, Typed.infer (S.at ((y, childTy) :: sourceLocals)) (.ident y) = some ⟨childTy, d⟩) ∧
    ((Source.locOK childTy (some loc) true = false ∧
      Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
     (Source.locOK childTy (some loc) true = true ∧
      ((childTy.implicit S.isBase S.mapFree childTy = false ∧
        Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
       (childTy.implicit S.isBase S.mapFree childTy = true ∧
        ∃ d, Source.StmtD.inferSimple S (k := .body) sourceLocals stmt =
          some ⟨(y, childTy) :: sourceLocals, d⟩)))) := by
  dsimp only
  refine ⟨capture_mem_nested_array_context C S L x loc hl w rows locals aligned prior run,
    infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "mv" next))).nodes.length, ?_⟩
  apply array_head_zero_decl_outcome
  have hw := (ErasedWitness.array w).source C
  simp only [Source.Syn.ty, Option.getD_some, hw]
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
