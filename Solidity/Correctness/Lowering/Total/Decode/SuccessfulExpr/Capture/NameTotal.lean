import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarRetained
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ReferenceContext
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.IntrinsicLookup
/-!
Every successful name capture under a retained context, with no selection premise: the
intrinsic selection is split exhaustively. A selected reference is kept with its context, and
its raw spelling has a Source child or is absent on both sides; a scalar selected under its
own spelling has its Source child and, when captured, a fresh slot. The three residual classes
(no local, a distinct spelling with the same parsed name, a non-value binding) are named and
keep only the exact producer outcome. For no local, `capture_unbound_name` refines that
outcome: kept, or a primitive state variable's read or a function tag in a new `se` slot.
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
omit [FreshNames] in
private theorem litAt_inv {Γ : NCtx} {p : PrimTy} {n : Int} {w : Simple C Γ.ctx p}
    (h : litAt C Γ p n = .ok w) : ∃ hr, w = .lit n hr := by
  unfold litAt at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · split at h <;> cases h

omit [FreshNames] in
/-- Generic in the primitive type, so that no range bound is unfolded. -/
private theorem tag_bind_inv {Γ : NCtx} {p : PrimTy} {r : Except String (Option Nat)}
    {msg : String} {t : TExpr C Γ.ctx}
    (hs : (do
      let l ← r
      match l with
      | some k => do
        let w ← litAt C Γ p (k : Int)
        pure (TExpr.val p (.simple w))
      | none => throw msg) = Except.ok t) :
    ∃ (k : Nat) (h : p.inRange k = true), r = .ok (some k) ∧ t = .val p (.simple (.lit k h)) := by
  cases r with
  | error err => cases hs
  | ok l =>
    cases l with
    | none => cases hs
    | some k =>
      cases hl : litAt C Γ p (k : Int) with
      | error err =>
        simp only [bind, Except.bind, hl] at hs
        cases hs
      | ok w =>
        simp only [bind, Except.bind, hl, pure, Except.pure] at hs
        cases hs
        obtain ⟨h, rfl⟩ := litAt_inv C hl
        exact ⟨k, h, rfl, rfl⟩

/-- Synthesis of a name with no local binding: the root of a state variable, or the tag of a
function taken as a value. -/
theorem synth_unbound_name (Γ : NCtx) (x : String)
    (unbound : Γ.lookupTy (Var.ofName x) = none)
    {t : TExpr C Γ.ctx} (hs : synth C Γ (.name x) = .ok t) :
    (∃ T, ∃ hr : C.rootType x = some T, t = .path T (.loc (.root x hr))) ∨
    (C.rootType x = none ∧ ∃ (k : Nat) (h : PrimTy.uint.inRange k = true),
      fnTag C x = .ok (some k) ∧ t = .val .uint (.simple (.lit k h))) := by
  rw [synth] at hs
  split at hs
  all_goals try (rename_i found; rw [unbound] at found; cases found)
  split at hs
  · rename_i T hr
    cases hs
    exact .inl ⟨T, hr, rfl⟩
  · rename_i hr
    refine .inr ⟨hr, ?_⟩
    obtain ⟨k, h, tag, rfl⟩ := tag_bind_inv C hs
    exact ⟨k, h, tag, rfl⟩

private theorem unbound_reference_kept (x : String) (locals : ECtx)
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    (hs : (∃ (R : RefTy) (sp : SPath C locals.toNCtx.ctx (.ref R)),
      synth C locals.toNCtx (.name x) = .ok (.path (.ref R) sp)) ∨
      (∃ (R : RefTy) (mp : MPath C locals.toNCtx.ctx (.ref R)),
      synth C locals.toNCtx (.name x) = .ok (.mpath (.ref R) mp))) :
    captureExpr C (.name x) sc (locals, next) memo =
      .ok ((([], .name x), (locals, next)), memo) := by
  unfold captureExpr
  extract_lets tail
  have ht (u : PUnit) : tail u sc (locals, next) memo =
      .ok ((([], .name x), (locals, next)), memo) := by
    dsimp only [tail]
    simp only [synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure,
      StateT.lift, Except.bind, Except.pure, liftM, monadLift, MonadLift.monadLift]
    rcases hs with ⟨R, sp, h⟩ | ⟨R, mp, h⟩ <;> rw [h] <;> rfl
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]
  cases hn : Var.ofName x with
  | user n => simp only; exact ht PUnit.unit
  | fresh base i =>
    simp only
    change (if ((C.rootType x).isSome || sc.mutableFreshNames.contains x ||
        sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) then
      tail PUnit.unit else pure ([], .name x)) sc (locals, next) memo = _
    split
    · exact ht PUnit.unit
    · rfl

/-- Every successful capture of a name with no local binding. It is kept (a state reference,
or an unguarded fresh spelling, which the producer passes through without synthesis), or it
reads a state variable of a primitive type into the slot `se{next}`, or it holds the tag of a
function taken as a value there; in both slot cases the name passed `checkFresh`. A state
reference is never captured. -/
theorem capture_unbound_name (locals : ECtx) (x : String)
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    memo1 = memo ∧
    ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next) ∨
     (∃ p, ∃ hr : C.rootType x = some (.prim p),
        checkFresh C locals y = .ok () ∧
        out = ([.of locals.toNCtx (.declLocal p (.fresh "se" next)
          (some (.read (.root x hr))))], .name y) ∧
        locals1 = (y, .val p (widthIn C locals (.name x)) (scalarShape C locals (.name x))) ::
          locals ∧ next1 = next + 1) ∨
     (C.rootType x = none ∧ ∃ (k : Nat) (h : PrimTy.uint.inRange k = true),
        fnTag C x = .ok (some k) ∧ checkFresh C locals y = .ok () ∧
        out = ([.of locals.toNCtx (.declLocal .uint (.fresh "se" next)
          (some (.simple (.lit k h))))], .name y) ∧
        locals1 = (y, .val .uint (widthIn C locals (.name x))
          (scalarShape C locals (.name x))) :: locals ∧ next1 = next + 1)) := by
  obtain ⟨same, outcome, _⟩ := captureExpr_success C (.name x) sc locals next memo out locals1
    next1 memo1 run
  refine ⟨same, ?_⟩
  cases outcome with
  | kept => exact .inl ⟨rfl, rfl, rfl⟩
  | scalar p v child fresh =>
    obtain ⟨t, synthesized, value⟩ := child
    rcases synth_unbound_name C locals.toNCtx x unbound synthesized with
      ⟨T, hr, rfl⟩ | ⟨none, k, h, tag, rfl⟩
    · cases T with
      | prim q =>
        cases value
        exact .inr (.inl ⟨p, hr, fresh, rfl, rfl, rfl⟩)
      | ref R => cases value
    · cases value
      exact .inr (.inr ⟨none, k, h, tag, fresh, rfl, rfl, rfl⟩)
  | storage R sp child fresh =>
    rw [unbound_reference_kept C x locals sc next memo (.inl ⟨R, sp, child⟩)] at run
    cases run
  | memory R mp child fresh =>
    rw [unbound_reference_kept C x locals sc next memo (.inr ⟨R, mp, child⟩)] at run
    cases run

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
