import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.IntrinsicLookup
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSynthesis
/-! Actual scalar child synthesis and Source inference retain the distinct-spelling alias branch. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- The selected scalar child is synthesized in every case. If the selected spelling matches,
its Source child is derived; a distinct parsed alias remains an explicit alternative. -/
theorem selected_scalar_child_classification (S : Source.Ctx) (locals : ECtx)
    (L : List (String × STy)) (context : RetainedContext locals L)
    (x : String) (p : PrimTy)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.val p)) :
    (∃ v, synth C locals.toNCtx (.name x) = .ok (.val p v)) ∧
    ∃ (pre suffix : ECtx) (y : String) (binding : LocalTy),
      locals = pre ++ (y, binding) :: suffix ∧
      (∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName x) ∧
      binding.toLTy = .val p ∧
      ((y = x ∧ Semantics.lookupBy x locals = some binding ∧
        ∃ τ, RetainedBinding binding τ ∧ Semantics.lookupBy x L = some τ ∧
          ∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩) ∨
        (y ≠ x ∧ Var.ofName y = Var.ofName x)) := by
  refine ⟨synth_name_selected_scalar C locals x p found, ?_⟩
  obtain ⟨pre, suffix, y, binding, split, miss, type, outcome⟩ :=
    lookupTy_spelling_outcome x locals (.val p) found
  refine ⟨pre, suffix, y, binding, split, miss, type, ?_⟩
  rcases outcome with ⟨same, raw⟩ | alias
  · exact .inl ⟨same, raw, context.infer_lookup S x raw⟩
  · exact .inr alias
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
