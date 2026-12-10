import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarRetained
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ReferenceContext
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.IntrinsicLookup
/-!
Every successful name capture under a retained context, with no selection premise: the
intrinsic selection is split exhaustively. A selected reference is kept with its context, and
its raw spelling has a Source child or is absent on both sides; a scalar selected under its
own spelling has its Source child and, when captured, a fresh slot. The three residual classes
(no local, a distinct spelling with the same parsed name, a non-value binding) are named and
keep only the exact producer outcome.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (STy Typed)
variable (C : Contract) [FreshNames]

/-- The intrinsic slot a raw name selects, split by what the raw lookup can say about it. -/
theorem name_selection_cases (x : String) (locals : ECtx) :
    (∃ R, locals.toNCtx.lookupTy (Var.ofName x) = some (.alias R) ∨
      locals.toNCtx.lookupTy (Var.ofName x) = some (.mem R)) ∨
    (∃ p bits rows, locals.toNCtx.lookupTy (Var.ofName x) = some (.val p) ∧
      Semantics.lookupBy x locals = some (.val p bits rows)) ∨
    (∀ entry ∈ locals, Var.ofName entry.1 ≠ Var.ofName x) ∨
    (∃ y, y ≠ x ∧ Var.ofName y = Var.ofName x ∧ y ∈ locals.map Prod.fst) ∨
    (∃ τ, locals.toNCtx.lookupTy (Var.ofName x) = some τ ∧
      (τ = .old ∨ τ = .oldNet ∨ τ = .kint)) := by
  cases found : locals.toNCtx.lookupTy (Var.ofName x) with
  | none => exact .inr (.inr (.inl ((lookupTy_none_iff x locals).mp found)))
  | some τ =>
    cases τ with
    | alias R => exact .inl ⟨R, .inl rfl⟩
    | mem R => exact .inl ⟨R, .inr rfl⟩
    | old => exact .inr (.inr (.inr (.inr ⟨_, rfl, .inl rfl⟩)))
    | oldNet => exact .inr (.inr (.inr (.inr ⟨_, rfl, .inr (.inl rfl)⟩)))
    | kint => exact .inr (.inr (.inr (.inr ⟨_, rfl, .inr (.inr rfl)⟩)))
    | val p =>
      obtain ⟨pre, suffix, y, binding, split, _, type, ⟨_, agree⟩ | ⟨differs, same⟩⟩ :=
        lookupTy_spelling_outcome x locals _ found
      · cases binding <;> cases type
        exact .inr (.inl ⟨p, _, _, rfl, agree⟩)
      · exact .inr (.inr (.inr (.inl ⟨y, differs, same, by simp [split]⟩)))

/-- Every successful capture of a name in a retained context. A selected reference is kept:
no slot is allocated, the context is retained unchanged, and the raw spelling either has its
Source child or is absent from both local lists. A scalar selected under its own spelling
has its Source child and is either kept or captured in a fresh slot whose read is inferred.
The last three branches are the residual classes, for which only `Outcome` is claimed. -/
theorem capture_name_total (S : Source.Ctx) (locals : ECtx) (L : List (String × STy))
    (context : RetainedContext locals L) (x : String)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    memo1 = memo ∧ Outcome C (.name x) locals next out locals1 next1 ∧
    ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ RetainedContext locals1 L ∧
      ((∃ binding τ, Semantics.lookupBy x locals = some binding ∧
        RetainedBinding binding τ ∧ Semantics.lookupBy x L = some τ ∧
        ∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩) ∨
       (Semantics.lookupBy x locals = none ∧ Semantics.lookupBy x L = none))) ∨
     (∃ p bits rows σ, Semantics.lookupBy x locals = some (.val p bits rows) ∧
      Semantics.lookupBy x L = some σ ∧
      (∃ d, Typed.infer (S.at L) (.ident x) = some ⟨σ, d⟩) ∧
      ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ RetainedContext locals1 L) ∨
       (locals1 = (y, .val p bits (scalarShape C locals (.name x))) :: locals ∧
        next1 = next + 1 ∧ Var.ofName y = .fresh "se" next ∧
        RetainedContext locals1 ((y, σ) :: L) ∧
        ∃ d, Typed.infer (S.at ((y, σ) :: L)) (.ident y) = some ⟨σ, d⟩))) ∨
     (∀ entry ∈ locals, Var.ofName entry.1 ≠ Var.ofName x) ∨
     (∃ z, z ≠ x ∧ Var.ofName z = Var.ofName x ∧ z ∈ locals.map Prod.fst) ∨
     (∃ τ, locals.toNCtx.lookupTy (Var.ofName x) = some τ ∧
       (τ = .old ∨ τ = .oldNet ∨ τ = .kint))) := by
  obtain ⟨same, outcome, _⟩ := captureExpr_success C (.name x) sc locals next memo out locals1
    next1 memo1 run
  refine ⟨same, outcome, ?_⟩
  rcases name_selection_cases x locals with ⟨R, found⟩ | ⟨p, bits, rows, selected, raw⟩ | rest
  · obtain ⟨output, kept, counter, _, retained, child⟩ :=
      capture_reference_selected_context C S locals L context x R found run
    exact .inl ⟨output, kept, counter, retained, child⟩
  · obtain ⟨σ, source, child, _, result⟩ :=
      capture_scalar_name_retained C S locals L context x p bits rows selected raw run
    refine .inr (.inl ⟨p, bits, rows, σ, raw, source, child, ?_⟩)
    rcases result with kept | ⟨_, _, bindings, counter, name, _, retained, read⟩
    · exact .inl kept
    · exact .inr ⟨bindings, counter, name, retained, read⟩
  · exact .inr (.inr rest)
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
