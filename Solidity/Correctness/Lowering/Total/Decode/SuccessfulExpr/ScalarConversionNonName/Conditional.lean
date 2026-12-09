import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarRecapture
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.FreshName

/-! Non-name scalar initializers keep the actual initializer-conversion outcome. For an actual
successful `captureExpr`/`freshCapture` run on the initializer `r` of the unchanged declaration
`T z = e`, the only assumption about the Source initializer `e` is the named hypothesis
`child : Typed.infer (S.at L) e = some ⟨σ, d⟩`, the form `ScalarKind.decl_result` and
`ScalarDeclResult` consume; the plan step `w2e-capture-scalar-conversion-non-name` discharges it
(from `w2e-scalar-initializer-child-inference`). Under `child` and the run alone this module proves
the unchanged verdict, the capture read at `σ` with the same verdict, the emitted statement, the
lowered primitive, width (`widthIn`), rows (`scalarShape`), generated name, counter, and the
acceptance and refusal boundaries.

Agreement of the lowered slot with `σ` (exact width and signedness at `σ`, retained-context
extension) is stated with one further premise: a `RetainedBinding` of the actual slot at `σ`.
It is not derivable from `child` and the run: nothing ties the raw `r` to `e`, and
`slot_needs_binding` (in the examples) is an actual `bool` capture with a `uint8` child, where the
unconditional claim fails. The binding is an open, named hypothesis inside the conclusion only;
the plan step `w2e-capture-scalar-conversion-non-name` discharges it, using the raw/Source
correspondence of its dependency `w2e-scalar-initializer-child-inference`. Here a concrete binding
is discharged per example (`cond_slot_retained`). The universal rational-initializer execution proof is not claimed here.
The target `Solidity.Goals.lowerLoopsCorrect` remains Unstated (H3285). -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarConversionNonName
open Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- Postcondition of capturing the initializer `r` (Source `e`, type `σ`) of the unchanged
`T z = e`. Passthrough leaves the declaration as written. The fresh scalar branch records the
exact statement, lowered primitive (signedness), width, metadata rows, generated name and counter;
the capture is read in Source at the child's type `σ` (given by `child`, not derived from the run),
so `T z = se` carries the same verdict. A reference capture (`sp`/`mv`) keeps the same Source
verdict over its generated name; its emitted statement is `Outcome.storage`/`Outcome.memory`'s. -/
def NonNameConversion (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy)) (z : String)
    (r : RawExpr) (e : Syn .expr) (σ : STy) (locals : ECtx) (next : Nat)
    (out : SProg C × RawExpr) (locals1 : ECtx) (next1 : Nat) : Prop :=
  let y := toString (Var.fresh "se" next)
  let verdict := σ.implicit S.isBase S.mapFree k.ty
  ScalarDeclResult k S L z e verdict ∧
  ((out = ([], r) ∧ locals1 = locals ∧ next1 = next) ∨
    (∃ (p : PrimTy) (t : TExpr C locals.toNCtx.ctx) (v : Val C locals.toNCtx.ctx p),
      synth C locals.toNCtx r = .ok t ∧ t.toVal? = some ⟨p, v⟩ ∧
      out = ([.of locals.toNCtx (.declLocal p (.fresh "se" next) (some v))], .name y) ∧
      locals1 = (y, .val p (widthIn C locals r) (scalarShape C locals r)) :: locals ∧
      next1 = next + 1 ∧ Var.ofName y = .fresh "se" next ∧ checkFresh C locals y = .ok () ∧
      (∃ d, Typed.infer (S.at ((y, σ) :: L)) (.ident y) = some ⟨σ, d⟩) ∧
      -- the capture's own declaration, when `σ` has an elementary spelling
      (∀ j : ScalarKind, j.ty = σ → ∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem j.elem) none y) (.some e)) = some ⟨(y, σ) :: L, sd⟩) ∧
      ScalarDeclResult k S ((y, σ) :: L) z (.ident y) verdict ∧
      -- given a `RetainedBinding` of the actual slot (not derivable from `child`; see the module
      -- doc), the slot extends the context and has the width and sign of `σ`
      (RetainedBinding (.val p (widthIn C locals r) (scalarShape C locals r)) σ →
        (RetainedContext locals L → RetainedContext locals1 ((y, σ) :: L)) ∧
        ∀ j : ScalarKind, j.ty = σ → p = j.prim ∧ widthIn C locals r = j.bits)) ∨
    ∃ (base w : String) (slot : LocalTy), (base = "sp" ∨ base = "mv") ∧
      w = toString (Var.fresh base next) ∧ out.2 = .name w ∧
      locals1 = (w, slot) :: locals ∧ next1 = next + 1 ∧ Var.ofName w = .fresh base next ∧
      checkFresh C locals w = .ok () ∧
      (RetainedBinding slot σ → RetainedContext locals L → RetainedContext locals1 ((w, σ) :: L)) ∧
      (∃ d, Typed.infer (S.at ((w, σ) :: L)) (.ident w) = some ⟨σ, d⟩) ∧
      ScalarDeclResult k S ((w, σ) :: L) z (.ident w) verdict)

/-- Actual non-name capture preserves the unchanged declaration's conversion verdict.
The run fixes the branch, statement, slot, name and counter; the explicit `child` fixes the
initializer's Source type `σ`, and both verdicts follow in Source alone. `k` and `z` are
unconstrained; the parent's own lowering of `T z = …` is not described. -/
theorem capture_scalar_nonname_conversion (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × STy)) (z : String) (r : RawExpr) {e : Syn .expr} {σ : STy}
    {d : Typed (S.at L) e σ} (child : Typed.infer (S.at L) e = some ⟨σ, d⟩)
    {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C r sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧ NonNameConversion C k S L z r e σ locals next out locals1 next1 := by
  obtain ⟨memoEq, outcome, -⟩ :=
    captureExpr_success C r sc locals next memo out locals1 next1 memo1 run
  refine ⟨memoEq, k.decl_result S L z child, ?_⟩
  have capture (w : String) :
      ∃ d, Typed.infer (S.at ((w, σ) :: L)) (.ident w) = some ⟨σ, d⟩ :=
    infer_capture S L w σ (Syn.ident w).nodes.length
  cases outcome with
  | kept => exact .inl ⟨rfl, rfl, rfl⟩
  | scalar p v synthesized fresh =>
    obtain ⟨t, synthesized, value⟩ := synthesized
    obtain ⟨d1, captured⟩ := capture (toString (Var.fresh "se" next))
    refine .inr (.inl ⟨p, t, v, synthesized, value, rfl, rfl, rfl,
      fresh_roundTrip "se" (by simp) next, fresh, ⟨d1, captured⟩, ?_,
      k.decl_result S _ z captured, fun binding => ⟨fun prior => .cons _ binding prior, ?_⟩⟩)
    · rintro j rfl
      exact j.infer_decl S L _ child
    · rintro j rfl
      exact RetainedBinding.kind_exact j binding
  | storage R sp synthesized fresh =>
    obtain ⟨d1, captured⟩ := capture (toString (Var.fresh "sp" next))
    exact .inr (.inr ⟨"sp", _, _, .inl rfl, rfl, rfl, rfl, rfl,
      fresh_roundTrip "sp" (by simp) next, fresh, fun binding prior => .cons _ binding prior,
      ⟨d1, captured⟩, k.decl_result S _ z captured⟩)
  | memory R mp synthesized fresh =>
    obtain ⟨d1, captured⟩ := capture (toString (Var.fresh "mv" next))
    exact .inr (.inr ⟨"mv", _, _, .inr rfl, rfl, rfl, rfl, rfl,
      fresh_roundTrip "mv" (by simp) next, fresh, fun binding prior => .cons _ binding prior,
      ⟨d1, captured⟩, k.decl_result S _ z captured⟩)

/-- Refusal boundary: when Source refuses the unchanged `T z = e`, the conversion check failed
and the declaration reading any actual capture is refused as well. No context with `z` is
claimed. -/
theorem NonNameConversion.refused {k S L z r e σ locals next}
    {out : SProg C × RawExpr} {locals1 next1}
    (result : NonNameConversion C k S L z r e σ locals next out locals1 next1)
    (refused : Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some e)) = none) :
    σ.implicit S.isBase S.mapFree k.ty = false ∧
    (out = ([], r) ∨ ∃ w, out.2 = .name w ∧ Source.StmtD.inferSimple S (k := .body)
      ((w, σ) :: L) (.declVar (.varDecl (.elem k.elem) none z) (.some (.ident w))) = none) := by
  obtain ⟨unchanged, branch⟩ := result
  have verdict : σ.implicit S.isBase S.mapFree k.ty = false := by
    rw [unchanged.verdict, refused]; rfl
  refine ⟨verdict, ?_⟩
  rcases branch with ⟨output, _⟩ | ⟨_, _, _, _, _, output, _, _, _, _, _, _, after, _⟩ |
    ⟨_, w, _, _, _, output, _, _, _, _, _, _, after⟩
  · exact .inl output
  · exact .inr ⟨_, output ▸ rfl, verdict ▸ after |>.refused⟩
  · exact .inr ⟨w, output, verdict ▸ after |>.refused⟩

/-- Acceptance boundary: an accepted unchanged `T z = e` has exactly the declared head, and the
declaration reading any actual capture is accepted at the same head over the capture. -/
theorem NonNameConversion.accepted {k S L z r e σ locals next}
    {out : SProg C × RawExpr} {locals1 next1}
    (result : NonNameConversion C k S L z r e σ locals next out locals1 next1) {res}
    (accepted : Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none z) (.some e)) = some res) :
    σ.implicit S.isBase S.mapFree k.ty = true ∧ res.1 = (z, k.ty) :: L ∧
    (out = ([], r) ∨ ∃ w, out.2 = .name w ∧ ∃ sd, Source.StmtD.inferSimple S (k := .body)
      ((w, σ) :: L) (.declVar (.varDecl (.elem k.elem) none z) (.some (.ident w))) =
        some ⟨(z, k.ty) :: (w, σ) :: L, sd⟩) := by
  obtain ⟨unchanged, branch⟩ := result
  have verdict : σ.implicit S.isBase S.mapFree k.ty = true := by
    rw [unchanged.verdict, accepted]; rfl
  have head : res.1 = (z, k.ty) :: L := by
    obtain ⟨_, inferred⟩ := (verdict ▸ unchanged).accepted
    cases inferred.symm.trans accepted; rfl
  refine ⟨verdict, head, ?_⟩
  rcases branch with ⟨output, _⟩ | ⟨_, _, _, _, _, output, _, _, _, _, _, _, after, _⟩ |
    ⟨_, w, _, _, _, output, _, _, _, _, _, _, after⟩
  · exact .inl output
  · exact .inr ⟨_, output ▸ rfl, (verdict ▸ after).accepted⟩
  · exact .inr ⟨w, output, (verdict ▸ after).accepted⟩
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarConversionNonName
