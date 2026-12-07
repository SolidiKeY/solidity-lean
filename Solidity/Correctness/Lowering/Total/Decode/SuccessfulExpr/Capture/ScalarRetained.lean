import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarLookup
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSelection
/-! Arbitrary retained scalar rows preserve their Source interpretation through actual aligned name capture. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- Actual matching primitive selections preserve the raw binding's full retained interpretation.
No marker classifier or output-row hypothesis is imposed. Parsed aliases may still select
another value; this theorem proves type/context correspondence, not evaluation agreement. -/
theorem capture_scalar_name_retained (S : Source.Ctx) (locals : ECtx)
    (L : List (String × STy)) (context : RetainedContext locals L)
    (x : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat))
    (selected : locals.toNCtx.lookupTy (Var.ofName x) = some (.val p))
    (raw : Semantics.lookupBy x locals = some (.val p bits rows))
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    ∃ σ, Semantics.lookupBy x L = some σ ∧
      (∃ d, Typed.infer (S.at L) (.ident x) = some ⟨σ, d⟩) ∧ memo1 = memo ∧
      ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ RetainedContext locals1 L) ∨
        ∃ v : Val C locals.toNCtx.ctx p,
          out = ([.of locals.toNCtx (.declLocal p (.fresh "se" next) (some v))], .name y) ∧
          locals1 = (y, .val p bits (scalarShape C locals (.name x))) :: locals ∧
          next1 = next + 1 ∧ Var.ofName y = .fresh "se" next ∧
          checkFresh C locals y = .ok () ∧ RetainedContext locals1 ((y, σ) :: L) ∧
          ∃ d, Typed.infer (S.at ((y, σ) :: L)) (.ident y) = some ⟨σ, d⟩) := by
  obtain ⟨σ, binding, source, d, child⟩ := context.infer_lookup S x raw
  obtain ⟨memoEq, outcome⟩ := capture_name_selected_scalar C locals x p selected run
  refine ⟨σ, source, ⟨d, child⟩, memoEq, ?_⟩
  rcases outcome with ⟨output, same, counter⟩ | ⟨v, output, bindings, counter, fresh⟩
  · exact .inl ⟨output, same, counter, same.symm ▸ context⟩
  · have width := scalar_lookup_width C locals x p bits rows raw
    rw [width] at bindings
    refine .inr ⟨v, output, bindings, counter, fresh_roundTrip "se" (by simp) next,
      fresh, ?_, infer_capture S L _ σ (Syn.ident _).nodes.length⟩
    rw [bindings]
    exact .cons _ (retainedBinding_scalar_lookup C locals x p bits rows raw binding) context
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
