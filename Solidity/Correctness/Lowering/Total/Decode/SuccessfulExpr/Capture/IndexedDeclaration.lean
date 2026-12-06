import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Reference

/-! Exhaustive target resolution and declaration guards for actual array-head indexing. -/

namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)

/-- An unresolved target refuses an initialized declaration before child inference. -/
theorem infer_declInit_type_refused (S : Source.Ctx) (L : List (String × STy))
    (x : String) {k : Source.SCtx} {t : Syn .typeName} {l : Option Source.DataLoc}
    (e : Syn .expr)
    (ht : t.ty S.env S.scope (l.getD .memory) = none) :
    Source.StmtD.inferSimple S (k := k) L
      (.declVar (.varDecl t l x) (.some e)) = none := by
  simp only [Source.StmtD.inferSimple]
  split
  · rename_i u hu
    rw [ht] at hu
    cases hu
  · rfl

/-- Actual array-head child inference accompanies every target-resolution,
location and initializer-conversion outcome; no target interpretation is assumed. -/
theorem array_head_zero_decl_resolution (S : Source.Ctx) (L : List (String × STy))
    (x y : String) (loc : Source.DataLoc) (σ : STy)
    (t : Syn .typeName) (l : Option Source.DataLoc) :
    let sourceLocals := (x, STy.array loc σ none) :: L
    let stmt := Syn.declVar (.varDecl t l y)
      (.some (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))))
    (t.ty S.env S.scope (l.getD .memory) = none ∧
      Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
    ∃ τ, t.ty S.env S.scope (l.getD .memory) = some τ ∧
      ((Source.locOK τ l true = false ∧
        Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
       (Source.locOK τ l true = true ∧
        ((σ.implicit S.isBase S.mapFree τ = false ∧
          Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
         (σ.implicit S.isBase S.mapFree τ = true ∧
          ∃ d, Source.StmtD.inferSimple S (k := .body) sourceLocals stmt =
            some ⟨(y, τ) :: sourceLocals, d⟩)))) := by
  cases target : t.ty S.env S.scope (l.getD .memory) with
  | none => exact .inl ⟨rfl, infer_declInit_type_refused S _ y _ target⟩
  | some τ => exact .inr ⟨τ, rfl, array_head_zero_decl_outcome S L x y loc σ τ t l target⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
