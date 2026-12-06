import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.IndexedDeclaration
import Solidity.Correctness.Lowering.Total.ReferenceDecode

/-! Fixed-array head inference derives the literal bound and retains declaration refusals. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)

/-- The written positive fixed length resolves to its exact natural value. -/
theorem arrayLen_positive_literal (n : Nat) (positive : 0 < n) :
    Source.arrayLen (.some (.lit (.num (.dec n 0 0)))) = some (some n) :=
  ReferenceDecode.arrayLen_lenLit (Nat.ne_of_gt positive)

/-- A positive fixed array admits its actual zero index at every Source location. -/
theorem infer_fixed_head_zeroN (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (τ : STy) (n : Nat) (positive : 0 < n)
    (fuel : Nat) :
    ∃ d, Typed.inferN (fuel + 2) (S.at ((x, .array loc τ (some n)) :: L))
      (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))) = some ⟨τ, d⟩ := by
  obtain ⟨da, ha⟩ := infer_capture S L x (.array loc τ (some n)) fuel
  have hi : Typed.inferN (fuel + 1) (S.at ((x, .array loc τ (some n)) :: L))
      (.lit (.num (.dec 0 0 0))) =
      some ⟨.rational (Source.NumLit.dec 0 0 0).value, .const rfl rfl rfl⟩ := rfl
  have bound : Source.inBounds (.rational (Source.NumLit.dec 0 0 0).value) (some n) = true := by
    change decide ((0 : Int) < (n : Int)) = true
    simp only [decide_eq_true_eq, Int.natCast_pos]
    exact positive
  exact ⟨_, SuccessfulExpr.inferN_indexArray ha hi (by decide) bound⟩

/-- Ordinary Source inference admits the actual zero-index child of a positive fixed array. -/
theorem infer_fixed_head_zero (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (τ : STy) (n : Nat) (positive : 0 < n) :
    ∃ d, Typed.infer (S.at ((x, .array loc τ (some n)) :: L))
      (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))) = some ⟨τ, d⟩ :=
  infer_fixed_head_zeroN S L x loc τ n positive 2

/-- A zero-length fixed array refuses index zero after inferring both actual children. -/
theorem infer_fixed_head_zeroN_refused (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (τ : STy) (fuel : Nat) :
    Typed.inferN (fuel + 2) (S.at ((x, .array loc τ (some 0)) :: L))
      (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))) = none := by
  obtain ⟨da, ha⟩ := infer_capture S L x (.array loc τ (some 0)) fuel
  change (Typed.inferN (fuel + 1) _ (.ident x) >>= _) = none
  rw [ha]
  rfl

/-- Ordinary Source inference preserves the zero-length static-bound refusal. -/
theorem infer_fixed_head_zero_refused (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (τ : STy) :
    Typed.infer (S.at ((x, .array loc τ (some 0)) :: L))
      (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))) = none :=
  infer_fixed_head_zeroN_refused S L x loc τ 2

/-- Fixed-array initialized declarations resolve the target and both guards without child premises. -/
theorem fixed_head_zero_decl_resolution (S : Source.Ctx) (L : List (String × STy))
    (x y : String) (loc : Source.DataLoc) (σ : STy) (n : Nat) (positive : 0 < n)
    (t : Syn .typeName) (l : Option Source.DataLoc) :
    let sourceLocals := (x, STy.array loc σ (some n)) :: L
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
  obtain ⟨child, inferred⟩ := infer_fixed_head_zero S L x loc σ n positive
  cases target : t.ty S.env S.scope (l.getD .memory) with
  | none => exact .inl ⟨rfl, infer_declInit_type_refused S _ y _ target⟩
  | some τ =>
    refine .inr ⟨τ, rfl, ?_⟩
    cases hl : Source.locOK τ l true with
    | false => exact .inl ⟨rfl, infer_declInit_location_refused S _ y _ target hl⟩
    | true =>
      refine .inr ⟨rfl, ?_⟩
      cases hi : σ.implicit S.isBase S.mapFree τ with
      | false => exact .inl ⟨rfl, infer_declInit_conversion_refused S _ y target hl inferred hi⟩
      | true => exact .inr ⟨rfl, _, infer_declInit S _ y target hl inferred hi⟩
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
