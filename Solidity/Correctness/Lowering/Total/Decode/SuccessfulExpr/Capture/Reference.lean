import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base
/-! Named reference capture preserves arbitrary retained metadata and derives Source identifier inference. -/

namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

theorem synth_alias_cons (x : String) (R : RefTy)
    (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx ((x, .alias R rows) :: locals)) (.name x) =
      .ok (.path (.ref R) (.alias .here)) := by
  simp only [synth, ECtx.toNCtx, List.map_cons, LocalTy.toLTy, NCtx.lookupTy,
    ↓reduceIte, NCtx.idx, NCtx.find, Except.map]
  rfl

theorem synth_mem_cons (x : String) (R : RefTy)
    (rows : List (String × Nat)) (locals : ECtx) (hm : (Ty.ref R).mapFree = true) :
    synth C (ECtx.toNCtx ((x, .mem R rows) :: locals)) (.name x) =
      .ok (.mpath (.ref R) (.var .here hm)) := by
  simp only [synth, ECtx.toNCtx, List.map_cons, LocalTy.toLTy, NCtx.lookupTy,
    ↓reduceIte, NCtx.idx, NCtx.find, Except.map]
  split
  · rfl
  · rename_i h; simp_all

theorem synth_mem_cons_refused (x : String) (R : RefTy)
    (rows : List (String × Nat)) (locals : ECtx) (hm : (Ty.ref R).mapFree = false) :
    synth C (ECtx.toNCtx ((x, .mem R rows) :: locals)) (.name x) =
      .error s!"{x} is a memory local of a type that holds a mapping" := by
  simp only [synth, ECtx.toNCtx, List.map_cons, LocalTy.toLTy, NCtx.lookupTy,
    ↓reduceIte]
  split
  · rename_i h; simp_all
  · rfl

private theorem capture_name_reference (x : String) (locals : ECtx)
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

/-- Named storage references retain every row and both state layers. -/
theorem capture_alias_head (x : String) (R : RefTy) (rows : List (String × Nat))
    (locals : ECtx) (sc : ElabScope) (next : Nat) (memo : CallMemo) :
    captureExpr C (.name x) sc (((x, .alias R rows) :: locals), next) memo =
      .ok ((([], .name x), (((x, .alias R rows) :: locals), next)), memo) :=
  capture_name_reference C x _ sc next memo (Or.inl ⟨R, _, synth_alias_cons C x R rows locals⟩)

/-- A map-free memory head is retained even with noncanonical metadata. -/
theorem capture_mem_head (x : String) (R : RefTy) (rows : List (String × Nat))
    (locals : ECtx) (sc : ElabScope) (next : Nat) (memo : CallMemo)
    (hm : (Ty.ref R).mapFree = true) :
    captureExpr C (.name x) sc (((x, .mem R rows) :: locals), next) memo =
      .ok ((([], .name x), (((x, .mem R rows) :: locals), next)), memo) :=
  capture_name_reference C x _ sc next memo (Or.inr ⟨R, _, synth_mem_cons C x R rows locals hm⟩)

/-- Actual named alias capture preserves the supplied context and derives Source reading.
No child inference or output metadata premise is assumed. -/
theorem capture_alias_head_correspondence (S : Source.Ctx) (L : List (String × STy))
    (x : String) (R : RefTy) (rows : List (String × Nat)) (locals : ECtx) (σ : STy)
    (input : RetainedContext ((x, .alias R rows) :: locals) ((x, σ) :: L))
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    (out : SProg C × RawExpr) (locals' : ECtx) (next' : Nat) (memo' : CallMemo)
    (run : captureExpr C (.name x) sc (((x, .alias R rows) :: locals), next) memo =
      .ok ((out, (locals', next')), memo')) :
    out = ([], .name x) ∧ locals' = (x, .alias R rows) :: locals ∧
    next' = next ∧ memo' = memo ∧ RetainedContext locals' ((x, σ) :: L) ∧
    ∃ d, Typed.infer (S.at ((x, σ) :: L)) (.ident x) = some ⟨σ, d⟩ := by
  rw [capture_alias_head C x R rows locals sc next memo] at run
  cases run
  exact ⟨rfl, rfl, rfl, rfl, input, infer_capture S L x σ (Syn.ident x).nodes.length⟩

/-- Actual named mem capture preserves the supplied context and derives Source reading.
No child inference or output metadata premise is assumed. -/
theorem capture_mem_head_correspondence (S : Source.Ctx) (L : List (String × STy))
    (x : String) (R : RefTy) (rows : List (String × Nat)) (locals : ECtx) (σ : STy)
    (input : RetainedContext ((x, .mem R rows) :: locals) ((x, σ) :: L))
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    (hm : (Ty.ref R).mapFree = true)
    (out : SProg C × RawExpr) (locals' : ECtx) (next' : Nat) (memo' : CallMemo)
    (run : captureExpr C (.name x) sc (((x, .mem R rows) :: locals), next) memo =
      .ok ((out, (locals', next')), memo')) :
    out = ([], .name x) ∧ locals' = (x, .mem R rows) :: locals ∧
    next' = next ∧ memo' = memo ∧ RetainedContext locals' ((x, σ) :: L) ∧
    ∃ d, Typed.infer (S.at ((x, σ) :: L)) (.ident x) = some ⟨σ, d⟩ := by
  rw [capture_mem_head C x R rows locals sc next memo hm] at run
  cases run
  exact ⟨rfl, rfl, rfl, rfl, input, infer_capture S L x σ (Syn.ident x).nodes.length⟩

theorem capture_mem_head_success (x : String) (R : RefTy)
    (rows : List (String × Nat)) (locals : ECtx)
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    {out locals' next' memo'}
    (run : captureExpr C (.name x) sc (((x, .mem R rows) :: locals), next) memo =
      .ok ((out, (locals', next')), memo')) :
    out = ([], .name x) ∧ locals' = (x, .mem R rows) :: locals ∧
      next' = next ∧ memo' = memo := by
  cases hm : (Ty.ref R).mapFree with
  | true =>
    rw [capture_mem_head C x R rows locals sc next memo hm] at run
    cases run
    exact ⟨rfl, rfl, rfl, rfl⟩
  | false =>
    obtain ⟨same, outcome, _⟩ := captureExpr_success C (.name x) sc
      ((x, .mem R rows) :: locals) next memo out locals' next' memo' run
    have impossible {t}
        (hs : synth C (ECtx.toNCtx ((x, .mem R rows) :: locals)) (.name x) = .ok t) :
        False := by
      rw [synth_mem_cons_refused C x R rows locals hm] at hs
      cases hs
    cases outcome with
    | kept => exact ⟨rfl, rfl, rfl, same⟩
    | scalar p v child fresh =>
      obtain ⟨t, hs, _⟩ := child
      exact (impossible hs).elim
    | storage r path child fresh => exact (impossible child).elim
    | memory r path child fresh => exact (impossible child).elim

/-- Source reading is derived from the supplied head type for every successful
memory-head capture; retention follows whenever the input context is related. -/
theorem capture_mem_head_success_correspondence (S : Source.Ctx) (L : List (String × STy))
    (x : String) (R : RefTy) (rows : List (String × Nat)) (locals : ECtx) (σ : STy)
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    {out locals' next' memo'}
    (run : captureExpr C (.name x) sc (((x, .mem R rows) :: locals), next) memo =
      .ok ((out, (locals', next')), memo')) :
    out = ([], .name x) ∧ locals' = (x, .mem R rows) :: locals ∧
    next' = next ∧ memo' = memo ∧
    (∃ d, Typed.infer (S.at ((x, σ) :: L)) (.ident x) = some ⟨σ, d⟩) ∧
    (RetainedContext ((x, .mem R rows) :: locals) ((x, σ) :: L) →
      RetainedContext locals' ((x, σ) :: L)) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := capture_mem_head_success C x R rows locals sc next memo run
  exact ⟨rfl, rfl, rfl, rfl, infer_capture S L x σ (Syn.ident x).nodes.length, id⟩

theorem synth_alias_index_zero (x : String) (E : Ty)
    (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx ((x, .alias (.array E) rows) :: locals))
      (.index (.name x) (.num 0)) =
      .ok (.path E (.loc (.index (.arr .dyn) (.alias .here)
        (.simple (.lit 0 (by decide)))))) := by
  rw [synth]
  simp only [synth_alias_cons, bind, Except.bind]
  rw [check]
  rfl

theorem synth_mem_index_zero (x : String) (E : Ty)
    (rows : List (String × Nat)) (locals : ECtx)
    (hm : (Ty.ref (.array E)).mapFree = true) :
    synth C (ECtx.toNCtx ((x, .mem (.array E) rows) :: locals))
      (.index (.name x) (.num 0)) =
      .ok (.mpath E (.loc (.index .dyn (.var .here hm)
        (.simple (.lit 0 (by decide)))))) := by
  rw [synth]
  simp only [synth_mem_cons C x (.array E) rows locals hm, bind, Except.bind]
  rw [check]
  rfl
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
