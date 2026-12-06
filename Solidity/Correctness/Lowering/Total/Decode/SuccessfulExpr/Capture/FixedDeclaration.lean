import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.FixedContext
/-! Selected Source declaration correspondence for successful fixed storage capture. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- Actual fixed capture derives positivity, target resolution, child and fresh-id inference. -/
theorem capture_fixed_nested_declaration (S : Source.Ctx) (L : List (String × STy))
    (x : String) (n : Nat) {raw model canonical t τ}
    (w : ErasedWitness C S .storage raw model canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.array model) n)
      ((canonical.map fun (k,b) => ("[]" ++ k,b)).map fun (k,b) => ("[]" ++ k,b)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .alias (.fixed (.array model) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "sp" next)
    let childTy := STy.array .storage τ none
    let sourceLocals := (x, STy.array .storage childTy (some n)) :: L
    let stmt := Syn.declVar (.varDecl (.array t .none) (some .storage) y)
      (.some (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))))
    RetainedContext locals1 ((y, childTy) :: sourceLocals) ∧
    (∃ d, Typed.infer (S.at ((y, childTy) :: sourceLocals)) (.ident y) = some ⟨childTy, d⟩) ∧
    ((Source.locOK childTy (some .storage) true = false ∧
      Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
     (Source.locOK childTy (some .storage) true = true ∧
      ((childTy.implicit S.isBase S.mapFree childTy = false ∧
        Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
       (childTy.implicit S.isBase S.mapFree childTy = true ∧
        ∃ d, Source.StmtD.inferSimple S (k := .body) sourceLocals stmt =
          some ⟨(y, childTy) :: sourceLocals, d⟩)))) := by
  have hn : 0 < n := by
    cases n with
    | zero => rw [capture_alias_fixed_zero_refused C x (.array model) rows locals sc next memo] at run; cases run
    | succ k => exact Nat.zero_lt_succ k
  dsimp only
  refine ⟨capture_fixed_nested_context C S L x n w rows locals aligned prior run,
    infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "sp" next))).nodes.length, ?_⟩
  have target : (Syn.array t .none).ty S.env S.scope .storage = some (.array .storage τ none) := by
    simp only [Source.Syn.ty, (ErasedWitness.array w).source C]
  have h := fixed_head_zero_decl_resolution S L x (toString (Var.fresh "sp" next))
    .storage (.array .storage τ none) n hn (.array t .none) (some .storage)
  simp only [Option.getD_some] at h
  rcases h with ⟨bad, _⟩ | ⟨σ, typed, result⟩
  · rw [target] at bad; cases bad
  · rw [target] at typed
    cases Option.some.inj typed
    exact result
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
