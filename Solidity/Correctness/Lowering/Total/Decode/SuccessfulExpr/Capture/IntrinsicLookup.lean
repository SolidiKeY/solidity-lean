import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Lookup

/-! Intrinsic lookup selects the first parsed name, including distinct raw spellings that alias. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
variable [FreshNames]

/-- A prefix whose parsed names miss the query cannot change intrinsic lookup. -/
theorem lookupTy_skip_prefix (x : String) (pre suffix : ECtx)
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x) :
    NCtx.lookupTy (Var.ofName x) (ECtx.toNCtx (pre ++ suffix)) =
      NCtx.lookupTy (Var.ofName x) (ECtx.toNCtx suffix) := by
  induction pre with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.cons_append, ECtx.toNCtx, List.map_cons, NCtx.lookupTy,
      if_neg (miss entry (by simp))]
    exact ih (fun e he => miss e (by simp [he]))

/-- Success is exactly the first parsed-name match; raw spellings need not be equal. -/
theorem lookupTy_selection_iff (x : String) (locals : ECtx) (τ : LTy) :
    NCtx.lookupTy (Var.ofName x) locals.toNCtx = some τ ↔
      ∃ (pre suffix : ECtx) (y : String) (binding : LocalTy),
        locals = pre ++ (y, binding) :: suffix ∧
        (∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x) ∧
        Var.ofName y = Var.ofName x ∧ binding.toLTy = τ := by
  constructor
  · intro found
    induction locals with
    | nil => cases found
    | cons entry rest ih =>
      rcases entry with ⟨y, binding⟩
      by_cases same : Var.ofName y = Var.ofName x
      · simp only [ECtx.toNCtx, List.map_cons, NCtx.lookupTy, if_pos same] at found
        exact ⟨[], rest, y, binding, rfl, by simp, same, Option.some.inj found⟩
      · simp only [ECtx.toNCtx, List.map_cons, NCtx.lookupTy, if_neg same] at found
        obtain ⟨pre, suffix, z, t, split, miss, selected, type⟩ := ih found
        refine ⟨(y, binding) :: pre, suffix, z, t, ?_, ?_, selected, type⟩
        · simp only [List.cons_append, split]
        · intro entry member
          rcases List.mem_cons.mp member with rfl | member
          · exact same
          · exact miss entry member
  · rintro ⟨pre, suffix, y, binding, rfl, miss, selected, type⟩
    rw [lookupTy_skip_prefix x pre _ miss]
    simp only [ECtx.toNCtx, List.map_cons, NCtx.lookupTy, if_pos selected, type]

/-- Intrinsic lookup is absent exactly when every parsed local name misses the query. -/
theorem lookupTy_none_iff (x : String) (locals : ECtx) :
    NCtx.lookupTy (Var.ofName x) locals.toNCtx = none ↔
      ∀ entry ∈ locals, Var.ofName entry.1 ≠ Var.ofName x := by
  induction locals with
  | nil => simp [ECtx.toNCtx, NCtx.lookupTy]
  | cons entry rest ih =>
    rcases entry with ⟨y, binding⟩
    by_cases same : Var.ofName y = Var.ofName x
    · simp [ECtx.toNCtx, NCtx.lookupTy, same]
    · simpa [ECtx.toNCtx, NCtx.lookupTy, same] using ih

/-- Parsed-name avoidance also skips the prefix for raw lookup, without a converse claim. -/
theorem lookupBy_skip_parsed_prefix (x : String) (pre suffix : ECtx)
    (miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x) :
    Semantics.lookupBy x (pre ++ suffix) = Semantics.lookupBy x suffix := by
  induction pre with
  | nil => rfl
  | cons entry rest ih =>
    have different : x ≠ entry.1 := by
      intro eq
      exact miss entry (by simp) (congrArg Var.ofName eq.symm)
    simp only [List.cons_append, Semantics.lookupBy, if_neg different]
    exact ih (fun e he => miss e (by simp [he]))

/-- Actual selection either agrees with raw lookup or selects a distinct parsed-name alias. -/
theorem lookupTy_spelling_outcome (x : String) (locals : ECtx) (τ : LTy)
    (found : NCtx.lookupTy (Var.ofName x) locals.toNCtx = some τ) :
    ∃ (pre suffix : ECtx) (y : String) (binding : LocalTy),
      locals = pre ++ (y, binding) :: suffix ∧
      (∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x) ∧
      binding.toLTy = τ ∧
      ((y = x ∧ Semantics.lookupBy x locals = some binding) ∨
        (y ≠ x ∧ Var.ofName y = Var.ofName x)) := by
  obtain ⟨pre, suffix, y, binding, split, miss, selected, type⟩ :=
    (lookupTy_selection_iff x locals τ).mp found
  refine ⟨pre, suffix, y, binding, split, miss, type, ?_⟩
  by_cases same : y = x
  · refine .inl ⟨same, ?_⟩
    rw [split, lookupBy_skip_parsed_prefix x pre _ miss, same]
    simp only [Semantics.lookupBy, ↓reduceIte]
  · exact .inr ⟨same, selected⟩
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
