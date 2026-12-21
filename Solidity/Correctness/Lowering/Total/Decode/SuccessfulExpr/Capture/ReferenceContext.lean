import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ReferenceName
/-! Selected reference-name capture preserves context and derives raw Source lookup outcomes. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (STy Typed)
variable (C : Contract) [FreshNames]

/-- Every successful selected reference name is kept, including mapping-bearing memory
that bypasses synthesis. No map-free premise restricts the successful domain. -/
theorem capture_reference_selected_success (locals : ECtx) (x : String) (R : RefTy)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.alias R) ∨
      locals.toNCtx.lookupTy (Var.ofName x) = some (.mem R))
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ memo1 = memo := by
  rcases found with found | found
  · rw [capture_alias_selected C locals x R sc next memo found] at run
    cases run
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact capture_mem_selected_success C locals x R found run

/-- Actual successful reference-name capture retains all local rows and the Source context.
The queried raw spelling either supplies its own Source child or is absent from both local
lists. A parsed alias does not identify that child with the intrinsically selected reference. -/
theorem capture_reference_selected_context (S : Source.Ctx) (locals : ECtx)
    (L : List (String × STy)) (context : RetainedContext locals L)
    (x : String) (R : RefTy)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.alias R) ∨
      locals.toNCtx.lookupTy (Var.ofName x) = some (.mem R))
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    out = ([], .name x) ∧ locals1 = locals ∧ next1 = next ∧ memo1 = memo ∧
    RetainedContext locals1 L ∧
    ((∃ binding τ, Semantics.lookupBy x locals = some binding ∧
      RetainedBinding binding τ ∧ Semantics.lookupBy x L = some τ ∧
      ∃ d, Typed.infer (S.at L) (.ident x) = some ⟨τ, d⟩) ∨
     (Semantics.lookupBy x locals = none ∧ Semantics.lookupBy x L = none)) := by
  obtain ⟨output, same, counter, memoEq⟩ :=
    capture_reference_selected_success C locals x R found run
  refine ⟨output, same, counter, memoEq, same.symm ▸ context, ?_⟩
  cases raw : Semantics.lookupBy x locals with
  | none => exact .inr ⟨rfl, (context.lookup_none_iff x).mp raw⟩
  | some binding =>
    obtain ⟨τ, retained, source, child⟩ := context.infer_lookup S x raw
    exact .inl ⟨binding, τ, rfl, retained, source, child⟩
/-- Reference assignment is a refusal boundary: an assignment or compound assignment has no
successful capture, whatever the context (synthesis throws before any capture). -/
theorem capture_assign_refused (sc : ElabScope) (locals : ECtx) (next : Nat) (memo : CallMemo) :
    (∀ l r, captureExpr C (.assign l r) sc (locals, next) memo =
      .error "an assignment inside an expression in a conditional's branch") ∧
    (∀ op l r, captureExpr C (.opAssign op l r) sc (locals, next) memo =
      .error "an assignment inside an expression in a conditional's branch") := by
  constructor <;> intros <;>
    simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
      MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
      Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
      StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure] <;>
    rw [synth] <;> rfl

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
