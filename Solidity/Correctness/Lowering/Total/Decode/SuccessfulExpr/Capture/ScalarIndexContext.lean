import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndex
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndexRows
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.PrimitiveLocation
/-! Actual scalar array capture derives width, retained context and unchanged Source identity. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

private theorem scalar_map_locals {ec : ECtx} {y : String} {t : LocalTy}
    {next : Nat} {memo : CallMemo} {prog : SProg C} {out ec1 next1 memo1}
    (run : (checkFresh C ec y).map (fun _ =>
      (((prog, RawExpr.name y), ((y, t) :: ec, next + 1)), memo)) =
        .ok ((out, (ec1, next1)), memo1)) : ec1 = (y, t) :: ec := by
  cases fresh : checkFresh C ec y with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    exact (congrArg (fun z => z.1.2.1) eq).symm

/-- Actual scalar capture recovers the element width and transports its input interpretation.
Storage, memory and calldata inputs retain distinct array types; the new scalar is location-independent. -/
theorem capture_scalar_array_context (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.prim p)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, if memory then .mem (.array (.prim p)) rows else
        .alias (.array (.prim p)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    RetainedContext locals1
      ((toString (Var.fresh "se" next), τ) :: (x, .array loc τ none) :: L) := by
  have input : RetainedBinding (if memory then .mem (.array (.prim p)) rows else
      .alias (.array (.prim p)) rows) (.array loc τ none) := by
    cases memory with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢; cases hl; exact .storage C S (.array w) aligned
    | true => exact .memory C S loc hl (.array w) aligned
  have bindings : locals1 =
      (toString (Var.fresh "se" next), .val p ((Semantics.lookupBy "[]" rows).getD 256)
        (scalarShape C ((x, if memory then .mem (.array (.prim p)) rows else
          .alias (.array (.prim p)) rows) :: locals) (.index (.name x) (.num 0)))) ::
      (x, if memory then .mem (.array (.prim p)) rows else .alias (.array (.prim p)) rows) :: locals := by
    cases memory with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
      rw [capture_alias_scalar_index_zero_eq] at run
      exact scalar_map_locals C run
    | true =>
      simp only [↓reduceIte] at run ⊢
      rw [capture_mem_scalar_index_zero_eq] at run
      exact scalar_map_locals C run
  rw [bindings]
  exact .cons _ (.scalar C S (w.primitive_location .memory)
    (retainedRows_scalar_index C memory x p rows canonical locals aligned)) (.cons x input prior)
/-- Any index into a primitive storage array head synthesizes a value of its element type. -/
private theorem synth_alias_scalar_index (x : String) (k : RawExpr) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx)
    {t : TExpr C (ECtx.toNCtx ((x, .alias (.array (.prim p)) rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .alias (.array (.prim p)) rows) :: locals))
      (.index (.name x) k) = .ok t) :
    ∃ v, t.toVal? = some ⟨p, v⟩ := by
  rw [synth, synth_alias_cons] at hs
  simp only [bind, Except.bind] at hs
  split at hs
  · cases hs
  · cases hs; exact ⟨_, rfl⟩

/-- The memory counterpart of `synth_alias_scalar_index`. -/
private theorem synth_mem_scalar_index (x : String) (k : RawExpr) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx)
    {t : TExpr C (ECtx.toNCtx ((x, .mem (.array (.prim p)) rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .mem (.array (.prim p)) rows) :: locals))
      (.index (.name x) k) = .ok t) :
    ∃ v, t.toVal? = some ⟨p, v⟩ := by
  cases hm : (Ty.ref (.array (.prim p))).mapFree
  · rw [synth, synth_mem_cons_refused C x _ rows locals hm] at hs
    cases hs
  · rw [synth, synth_mem_cons C x _ rows locals hm] at hs
    simp only [bind, Except.bind] at hs
    split at hs
    · cases hs
    · cases hs; exact ⟨_, rfl⟩

/-- The element width of `x[k]` is the first original element row, at any index. -/
theorem scalar_index_width (memory : Bool) (x : String) (k : RawExpr) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthIn C ((x, if memory then .mem (.array (.prim p)) rows else
      .alias (.array (.prim p)) rows) :: locals) (.index (.name x) k) =
      (Semantics.lookupBy "[]" rows).getD 256 := by
  change (((pathWidth? C ((x, if memory then .mem (.array (.prim p)) rows else
      .alias (.array (.prim p)) rows) :: locals) (.index (.name x) k)).orElse
      (fun _ => some (.uint, 256))).map (·.2)).getD 256 = _
  unfold pathWidth?
  cases memory <;> simp [widthPath?, Semantics.lookupBy]

/-- `capture_scalar_array_context` at any index `k`, also for a function-typed element (its
witness has a `uint` model): the memo is unchanged, and the run either keeps the expression or
binds a fresh slot of the element's Source type with the retained context extended. Source
inference of `k` is not treated. -/
theorem capture_scalar_index_context (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (k : RawExpr) (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.prim p)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc
      (((x, if memory then .mem (.array (.prim p)) rows else
        .alias (.array (.prim p)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧ locals1 = (x, if memory then .mem (.array (.prim p)) rows
          else .alias (.array (.prim p)) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .array loc τ none) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have input : RetainedBinding (if memory then .mem (.array (.prim p)) rows else
      .alias (.array (.prim p)) rows) (.array loc τ none) := by
    cases memory with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢; cases hl; exact .storage C S (.array w) aligned
    | true => exact .memory C S loc hl (.array w) aligned
  have synthesis : ∃ (u : TExpr C (ECtx.toNCtx ((x, if memory then .mem (.array (.prim p)) rows
      else .alias (.array (.prim p)) rows) :: locals)).ctx) (v : _),
      synth C _ (.index (.name x) k) = .ok u ∧ u.toVal? = some ⟨p, v⟩ := by
    cases hs : synth C (ECtx.toNCtx ((x, if memory then .mem (.array (.prim p)) rows
        else .alias (.array (.prim p)) rows) :: locals)) (.index (.name x) k) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      cases memory with
      | false =>
        obtain ⟨v, hv⟩ := synth_alias_scalar_index C x k p rows locals hs
        exact ⟨u, v, rfl, hv⟩
      | true =>
        obtain ⟨v, hv⟩ := synth_mem_scalar_index C x k p rows locals hs
        exact ⟨u, v, rfl, hv⟩
  obtain ⟨u, v, hs, hv⟩ := synthesis
  rcases outcome.scalar_shape C hs hv (scalar_index_width C memory x k p rows locals) with
    kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings]
    exact .cons _ (.scalar C S (w.primitive_location .memory)
      (retainedRows_scalar_index_at C memory x k p rows canonical locals aligned))
      (.cons x input prior)
/-- Any index into a fixed-length primitive storage head synthesizes a value of its element
type; a literal index past the length is a synthesis error. -/
private theorem synth_alias_fixed_scalar_index (x : String) (k : RawExpr) (p : PrimTy) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx)
    {t : TExpr C (ECtx.toNCtx ((x, .alias (.fixed (.prim p) n) rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .alias (.fixed (.prim p) n) rows) :: locals))
      (.index (.name x) k) = .ok t) :
    ∃ v, t.toVal? = some ⟨p, v⟩ := by
  rw [synth, synth_alias_cons] at hs
  simp only [bind, Except.bind] at hs
  repeat' split at hs
  all_goals first | cases hs | (cases hs; exact ⟨_, rfl⟩) | skip
  all_goals exact ⟨_, rfl⟩

/-- The memory counterpart of `synth_alias_fixed_scalar_index`. -/
private theorem synth_mem_fixed_scalar_index (x : String) (k : RawExpr) (p : PrimTy) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx)
    {t : TExpr C (ECtx.toNCtx ((x, .mem (.fixed (.prim p) n) rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .mem (.fixed (.prim p) n) rows) :: locals))
      (.index (.name x) k) = .ok t) :
    ∃ v, t.toVal? = some ⟨p, v⟩ := by
  cases hm : (Ty.ref (.fixed (.prim p) n)).mapFree
  · rw [synth, synth_mem_cons_refused C x _ rows locals hm] at hs
    cases hs
  · rw [synth, synth_mem_cons C x _ rows locals hm] at hs
    simp only [bind, Except.bind] at hs
    repeat' split at hs
    all_goals first | cases hs | (cases hs; exact ⟨_, rfl⟩) | skip
    all_goals exact ⟨_, rfl⟩

/-- `scalar_index_width` for a fixed-length head. -/
theorem fixed_scalar_index_width (memory : Bool) (x : String) (k : RawExpr) (p : PrimTy)
    (n : Nat) (rows : List (String × Nat)) (locals : ECtx) :
    widthIn C ((x, if memory then .mem (.fixed (.prim p) n) rows else
      .alias (.fixed (.prim p) n) rows) :: locals) (.index (.name x) k) =
      (Semantics.lookupBy "[]" rows).getD 256 := by
  change (((pathWidth? C ((x, if memory then .mem (.fixed (.prim p) n) rows else
      .alias (.fixed (.prim p) n) rows) :: locals) (.index (.name x) k)).orElse
      (fun _ => some (.uint, 256))).map (·.2)).getD 256 = _
  unfold pathWidth?
  cases memory <;> simp [widthPath?, Semantics.lookupBy]

/-- The scalar producer's markers for `x[k]` do not see the head's length. -/
theorem scalarShape_fixed_primitive_index (memory : Bool) (x : String) (k : RawExpr) (p : PrimTy)
    (n : Nat) (rows : List (String × Nat)) (locals : ECtx) :
    scalarShape C ((x, if memory then .mem (.fixed (.prim p) n) rows else
      .alias (.fixed (.prim p) n) rows) :: locals) (.index (.name x) k) =
    scalarShape C ((x, if memory then .mem (.array (.prim p)) rows else
      .alias (.array (.prim p)) rows) :: locals) (.index (.name x) k) := by
  have raw (Γ : ECtx) := rawFnTyOfExpr?_other C Γ (.index (.name x) k)
    (by simp) (by simp) (by simp)
  have canon (Γ : ECtx) := fnTyOfExpr_other C Γ (.index (.name x) k)
    (by simp) (by simp) (by simp)
  cases memory <;>
    simp only [Bool.false_eq_true, ↓reduceIte, scalarShape,
      widthPath?, Semantics.lookupBy, ↓reduceIte, bind, Option.bind, pure,
      raw, canon, extMember?, bytesOf?_index, bytesOf?_name, markOf?]

/-- `capture_scalar_index_context` for a fixed-length head `x : E[n]` with primitive `E`, at
any index `k`. A literal index at or past `n` makes the run fail, so it is not a case here;
Source inference of `k` is not treated. -/
theorem capture_fixed_scalar_index_context (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (k : RawExpr) (n : Nat)
    (length : Source.arrayLen (.some (.lit (.num (.dec n 0 0)))) = some (some n))
    (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.prim p) n)
      (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc
      (((x, if memory then .mem (.fixed (.prim p) n) rows else
        .alias (.fixed (.prim p) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧ locals1 = (x, if memory then
          .mem (.fixed (.prim p) n) rows else .alias (.fixed (.prim p) n) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .array loc τ (some n)) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have input : RetainedBinding (if memory then .mem (.fixed (.prim p) n) rows else
      .alias (.fixed (.prim p) n) rows) (.array loc τ (some n)) := by
    cases memory with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢; cases hl
      exact .storage C S (.fixed n length w) aligned
    | true => exact .memory C S loc hl (.fixed n length w) aligned
  have synthesis : ∃ (u : TExpr C (ECtx.toNCtx ((x, if memory then .mem (.fixed (.prim p) n) rows
      else .alias (.fixed (.prim p) n) rows) :: locals)).ctx) (v : _),
      synth C _ (.index (.name x) k) = .ok u ∧ u.toVal? = some ⟨p, v⟩ := by
    cases hs : synth C (ECtx.toNCtx ((x, if memory then .mem (.fixed (.prim p) n) rows
        else .alias (.fixed (.prim p) n) rows) :: locals)) (.index (.name x) k) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      cases memory with
      | false =>
        obtain ⟨v, hv⟩ := synth_alias_fixed_scalar_index C x k p n rows locals hs
        exact ⟨u, v, rfl, hv⟩
      | true =>
        obtain ⟨v, hv⟩ := synth_mem_fixed_scalar_index C x k p n rows locals hs
        exact ⟨u, v, rfl, hv⟩
  obtain ⟨u, v, hs, hv⟩ := synthesis
  rcases outcome.scalar_shape C hs hv (fixed_scalar_index_width C memory x k p n rows locals) with
    kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, scalarShape_fixed_primitive_index]
    exact .cons _ (.scalar C S (w.primitive_location .memory)
      (retainedRows_scalar_index_at C memory x k p rows canonical locals aligned))
      (.cons x input prior)
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
