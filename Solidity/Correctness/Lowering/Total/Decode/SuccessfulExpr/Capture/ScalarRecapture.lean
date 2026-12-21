import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarLookup
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarConversion
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSelection
/-! Actual scalar name recapture retains primitive mismatches and Source conversion refusal. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed StmtD)
variable (C : Contract) [FreshNames]

/-- Actual selected scalar capture derives its raw Source child and metadata. A differing
intrinsic primitive remains explicit; an aligned primitive derives context extension and
both actual initializer-conversion outcomes without an inference or conversion premise. -/
theorem capture_scalar_name_conversion (k : ScalarKind) (S : Source.Ctx)
    (locals : ECtx) (L : List (String × STy)) (context : RetainedContext locals L)
    (x : String) (p : PrimTy) (rows : List (String × Nat))
    (selected : locals.toNCtx.lookupTy (Var.ofName x) = some (.val p))
    (raw : Semantics.lookupBy x locals = some (.val k.prim k.bits rows))
    (markers : k.markers rows)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    ∃ σ, Semantics.lookupBy x L = some σ ∧
      (∃ d, Typed.infer (S.at L) (.ident x) = some ⟨σ, d⟩) ∧ memo1 = memo ∧
      ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next) ∨
        ∃ v : Val C locals.toNCtx.ctx p,
          out = ([.of locals.toNCtx (.declLocal p (.fresh "se" next) (some v))], .name y) ∧
          locals1 = (y, .val p k.bits (scalarShape C locals (.name x))) :: locals ∧
          next1 = next + 1 ∧ Var.ofName y = .fresh "se" next ∧
          checkFresh C locals y = .ok () ∧
          (p ≠ k.prim ∨ (p = k.prim ∧ RetainedContext locals1 ((y, k.ty) :: L) ∧
            ((σ.implicit S.isBase S.mapFree k.ty = false ∧
              StmtD.inferSimple S (k := .body) L
                (.declVar (.varDecl (.elem k.elem) none y) (.some (.ident x))) = none) ∨
             (σ.implicit S.isBase S.mapFree k.ty = true ∧
              ∃ sd, StmtD.inferSimple S (k := .body) L
                (.declVar (.varDecl (.elem k.elem) none y) (.some (.ident x))) =
                  some ⟨(y, k.ty) :: L, sd⟩)) ∧
            ∃ d, Typed.infer (S.at ((y, k.ty) :: L)) (.ident y) = some ⟨k.ty, d⟩))) := by
  obtain ⟨σ, _, source, d, child⟩ := context.infer_lookup S x raw
  obtain ⟨memoEq, outcome⟩ := capture_name_selected_scalar C locals x p selected run
  refine ⟨σ, source, ⟨d, child⟩, memoEq, ?_⟩
  rcases outcome with kept | ⟨v, output, bindings, counter, fresh⟩
  · exact .inl kept
  · have width := scalar_lookup_width C locals x k.prim k.bits rows raw
    rw [width] at bindings
    refine .inr ⟨v, output, bindings, counter, fresh_roundTrip "se" (by simp) next, fresh, ?_⟩
    by_cases same : p = k.prim
    · refine .inr ⟨same, ?_, ?_, infer_capture S L _ k.ty (Syn.ident _).nodes.length⟩
      · rw [bindings, same]
        exact .cons _ (retainedBinding_scalar_lookup C locals x k.prim k.bits rows raw
          (.existing (.scalar (.ofKind k rows markers)))) context
      · exact k.decl_conversion_outcome S L _ child
    · exact .inl same
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
