import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base

/-! Retained contexts transport first-match local lookup to actual Source identifier inference. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)

/-- The first model binding selects the corresponding first Source binding, preserving shadowing. -/
theorem RetainedContext.lookup {locals : ECtx} {L : List (String × STy)}
    (context : RetainedContext locals L) (x : String) {binding : LocalTy}
    (found : Semantics.lookupBy x locals = some binding) :
    ∃ τ, Semantics.lookupBy x L = some τ ∧ RetainedBinding binding τ := by
  induction context with
  | nil => cases found
  | cons y relation prior ih =>
    by_cases same : x = y
    · subst y
      simp only [Semantics.lookupBy, ↓reduceIte] at found
      cases found
      exact ⟨_, by simp only [Semantics.lookupBy, ↓reduceIte], relation⟩
    · simp only [Semantics.lookupBy, if_neg same] at found ⊢
      exact ih found

/-- Missing local names agree on both sides; no environment-resolution claim is made for them. -/
theorem RetainedContext.lookup_none_iff {locals : ECtx} {L : List (String × STy)}
    (context : RetainedContext locals L) (x : String) :
    Semantics.lookupBy x locals = none ↔ Semantics.lookupBy x L = none := by
  induction context with
  | nil => simp only [Semantics.lookupBy]
  | cons y relation prior ih =>
    by_cases same : x = y
    · subst y; simp [Semantics.lookupBy]
    · simpa only [Semantics.lookupBy, if_neg same] using ih

/-- First-match Source lookup determines its actual local slot and the slot's type. -/
theorem source_lookup_slot (x : String) {L : List (String × STy)} {τ : STy}
    (found : Semantics.lookupBy x L = some τ) :
    ∃ i, (L.map Prod.fst).idxOf? x = some i ∧ (L.map Prod.snd)[i]? = some τ := by
  induction L with
  | nil => cases found
  | cons pair rest ih =>
    rcases pair with ⟨y, σ⟩
    by_cases same : x = y
    · subst y
      simp only [Semantics.lookupBy, ↓reduceIte] at found
      cases found
      exact ⟨0, by simp [List.idxOf?_cons], rfl⟩
    · simp only [Semantics.lookupBy, if_neg same] at found
      obtain ⟨i, index, typed⟩ := ih found
      refine ⟨i + 1, ?_, typed⟩
      simp [List.idxOf?_cons, same, Ne.symm same, index]

/-- Successful model lookup derives actual Source child inference at every positive fuel. -/
theorem RetainedContext.infer_lookupN (S : Source.Ctx) {locals : ECtx}
    {L : List (String × STy)} (context : RetainedContext locals L)
    (x : String) {binding : LocalTy} (found : Semantics.lookupBy x locals = some binding)
    (fuel : Nat) :
    ∃ τ, RetainedBinding binding τ ∧ Semantics.lookupBy x L = some τ ∧
      ∃ d, Typed.inferN (fuel + 1) (S.at L) (.ident x) = some ⟨τ, d⟩ := by
  obtain ⟨τ, lookup, relation⟩ := context.lookup x found
  obtain ⟨i, index, typed⟩ := source_lookup_slot x lookup
  have resolve : (S.at L).resolve x = some (.loc i) :=
    (Source.Resolves.inLocals i index).resolve
  exact ⟨τ, relation, lookup, _, ArgumentInference.inferN_loc resolve typed⟩

/-- Ordinary Source identifier inference follows from the retained first model lookup. -/
theorem RetainedContext.infer_lookup (S : Source.Ctx) {locals : ECtx}
    {L : List (String × STy)} (context : RetainedContext locals L)
    (x : String) {binding : LocalTy} (found : Semantics.lookupBy x locals = some binding) :
    ∃ τ, RetainedBinding binding τ ∧ Semantics.lookupBy x L = some τ ∧
      ∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩ :=
  context.infer_lookupN S x found (Syn.ident x).nodes.length
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
