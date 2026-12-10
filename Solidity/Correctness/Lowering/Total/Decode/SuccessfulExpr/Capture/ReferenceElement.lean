import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.SelfConversion
/-!
Actual capture of `x[0]` for a dynamic array whose element is any witnessed reference type
(struct, `bytes`, `string`, dynamic or fixed array, and in storage a mapping), not only an
array of arrays: retained context, slot read and accepted Source declaration. The element
witness, the input rows and the input context stay inputs; other index expressions and
fixed-length heads over these elements are not treated.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

omit [FreshNames] in
private theorem prefixed_root_absent (pre : String) (nonempty : pre.data ≠ [])
    (rows : List (String × Nat)) :
    Semantics.lookupBy "" (rows.map fun (k, n) => (pre ++ k, n)) = none := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have ne : "" ≠ pre ++ row.1 := by
      intro h
      have hd := congrArg String.data h
      simp only [String.data_append] at hd
      exact nonempty (List.append_eq_nil_iff.mp hd.symm).1
    simp only [List.map_cons, Semantics.lookupBy, if_neg ne, ih]

omit [FreshNames] in
/-- The canonical rows of a reference model carry no width row at their own root. -/
theorem ErasedWitness.reference_root_absent {S loc raw R canonical t τ}
    (h : ErasedWitness C S loc raw (.ref R) canonical t τ) :
    Semantics.lookupBy "" canonical = none := by
  have mapped (kw ws : List (String × Nat)) : Semantics.lookupBy ""
      (kw.map (fun (k, n) => ("{}" ++ k, n)) ++ ws.map fun (k, n) => ("[]" ++ k, n)) = none := by
    rw [RawTypeAgreement.lookupBy_append, prefixed_root_absent "{}" (by decide),
      prefixed_root_absent "[]" (by decide)]
    rfl
  have hashed (ws : List (String × Nat)) : Semantics.lookupBy ""
      (hashKeyRows ++ ws.map fun (k, n) => ("[]" ++ k, n)) = none := by
    rw [RawTypeAgreement.lookupBy_append, prefixed_root_absent "[]" (by decide)]
    rfl
  cases h with
  | existing h =>
    cases h with
    | atom _ shape _ => cases shape <;> rfl
    | structureType => rfl
    | array | fixed => exact prefixed_root_absent "[]" (by decide) _
    | mapping => exact mapped _ _
    | bytesMapping | stringMapping => exact hashed _
  | udvt _ _ _ _ _ _ shape _ => cases shape <;> rfl
  | array | fixed => exact prefixed_root_absent "[]" (by decide) _
  | mapping => exact mapped _ _
  | bytesMapping | stringMapping => exact hashed _

/-- Actual storage capture of the first element of `x : E[] storage` for a witnessed
reference element type `E`. -/
theorem capture_reference_element_accepted (S : Source.Ctx) (L : List (String × STy))
    (x : String) {raw R canonical t τ}
    (w : ErasedWitness C S .storage raw (.ref R) canonical t τ) (reference : τ.isRef = true)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.ref R)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .alias (.array (.ref R)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    Accepted S locals1 ((x, .array .storage τ none) :: L)
      (toString (Var.fresh "sp" next)) t (some .storage) (headZero x) τ := by
  obtain ⟨d, child⟩ := infer_array_head_zero S L x .storage τ
  refine ⟨?_, infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "sp" next))).nodes.length,
    w.infer_reference_decl C reference _ _ child⟩
  rw [capture_alias_index_zero_eq] at run
  cases fresh : checkFresh C ((x, .alias (.array (.ref R)) rows) :: locals)
      (toString (Var.fresh "sp" next)) with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    have bindings := congrArg (fun z => z.1.2.1) eq
    dsimp only at bindings
    rw [← bindings]
    exact .cons _ (.storage C S w
      (RetainedRows.array_under (.ref R) _ rows (w.reference_root_absent C) aligned))
      (.cons x (.storage C S (.array w) aligned) prior)

/-- The memory and calldata counterpart; the run itself excludes a mapping-bearing element. -/
theorem capture_mem_reference_element_accepted (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (hl : loc = .memory ∨ loc = .calldata)
    {raw R canonical t τ} (w : ErasedWitness C S loc raw (.ref R) canonical t τ)
    (reference : τ.isRef = true) (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.ref R)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.array (.ref R)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    Accepted S locals1 ((x, .array loc τ none) :: L)
      (toString (Var.fresh "mv" next)) t (some loc) (headZero x) τ := by
  obtain ⟨d, child⟩ := infer_array_head_zero S L x loc τ
  refine ⟨?_, infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "mv" next))).nodes.length,
    w.infer_reference_decl C reference _ _ child⟩
  have hm := capture_mem_index_zero_mapFree C x (.ref R) rows locals run
  rw [capture_mem_index_zero_eq C x R rows locals sc next memo hm] at run
  cases fresh : checkFresh C ((x, .mem (.array (.ref R)) rows) :: locals)
      (toString (Var.fresh "mv" next)) with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    have bindings := congrArg (fun z => z.1.2.1) eq
    dsimp only at bindings
    rw [← bindings]
    exact .cons _ (.memory C S loc hl w
      (RetainedRows.array_under (.ref R) _ rows (w.reference_root_absent C) aligned))
      (.cons x (.memory C S loc hl (.array w) aligned) prior)
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
