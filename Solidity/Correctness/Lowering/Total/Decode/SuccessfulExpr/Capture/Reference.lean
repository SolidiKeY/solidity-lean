import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSynthesis
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ArrayRows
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

/-- A name whose synthesis is a storage or memory reference is kept, with both state layers. -/
theorem capture_name_reference (x : String) (locals : ECtx)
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
/-- The actual index child is derived at every Source location, without a child-inference premise. -/
theorem infer_array_head_zeroN (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (τ : STy) (n : Nat) :
    ∃ d, Typed.inferN (n + 2) (S.at ((x, .array loc τ none) :: L))
      (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))) = some ⟨τ, d⟩ := by
  obtain ⟨da, ha⟩ := infer_capture S L x (.array loc τ none) n
  have hi : Typed.inferN (n + 1) (S.at ((x, .array loc τ none) :: L))
      (.lit (.num (.dec 0 0 0))) =
      some ⟨.rational (Source.NumLit.dec 0 0 0).value, .const rfl rfl rfl⟩ := rfl
  exact ⟨_, SuccessfulExpr.inferN_indexArray ha hi (by decide) (by decide)⟩

theorem infer_array_head_zero (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (τ : STy) :
    ∃ d, Typed.infer (S.at ((x, .array loc τ none) :: L))
      (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))) = some ⟨τ, d⟩ :=
  infer_array_head_zeroN S L x loc τ 2

/-- Indexing a reference-array head rebases its original rows before allocation. -/
theorem alias_index_zero_shape (x : String) (R : RefTy)
    (rows : List (String × Nat)) (locals : ECtx) :
    exprShape C ((x, .alias (.array (.ref R)) rows) :: locals)
      (.index (.name x) (.num 0)) = shapeUnder rows "[]" := by
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy]

/-- Exact storage-index capture, retaining arbitrary metadata, state and freshness refusal. -/
theorem capture_alias_index_zero_eq (x : String) (R : RefTy)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo) :
    let ec : ECtx := (x, .alias (.array (.ref R)) rows) :: locals
    let y := toString (Var.fresh "sp" next)
    captureExpr C (.index (.name x) (.num 0)) sc (ec, next) memo =
      (checkFresh C ec y).map (fun _ =>
        ((([.of ec.toNCtx (.declStorage R (.fresh "sp" next)
          (some (.path (.loc (.index (.arr .dyn) (.alias .here)
            (.simple (.lit 0 (by decide))))))))], .name y),
          ((y, .alias R (shapeUnder rows "[]")) :: ec, next + 1)), memo)) := by
  dsimp only
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth_alias_index_zero]
  cases fresh : checkFresh C ((x, .alias (.array (.ref R)) rows) :: locals)
      (toString (Var.fresh "sp" next)) <;>
    simp only [SuccessfulExpr.captureRef_run, SuccessfulExpr.captureAs_run,
      alias_index_zero_shape, LocalTy.withShape, fresh, Except.map, Except.bind,
      pure, ReaderT.pure, StateT.pure, Except.pure] <;> rfl

/-- The inferred array child does not bypass either declaration refusal guard. -/
theorem array_head_zero_decl_outcome (S : Source.Ctx) (L : List (String × STy))
    (x y : String) (loc : Source.DataLoc) (σ τ : STy)
    (t : Syn .typeName) (l : Option Source.DataLoc)
    (target : t.ty S.env S.scope (l.getD .memory) = some τ) :
    let sourceLocals := (x, STy.array loc σ none) :: L
    let stmt := Syn.declVar (.varDecl t l y)
      (.some (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))))
    (Source.locOK τ l true = false ∧
      Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
    (Source.locOK τ l true = true ∧
      ((σ.implicit S.isBase S.mapFree τ = false ∧
        Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
       (σ.implicit S.isBase S.mapFree τ = true ∧
        ∃ d, Source.StmtD.inferSimple S (k := .body) sourceLocals stmt =
          some ⟨(y, τ) :: sourceLocals, d⟩))) := by
  obtain ⟨child, inferred⟩ := infer_array_head_zero S L x loc σ
  cases hl : Source.locOK τ l true with
  | false => exact .inl ⟨rfl, infer_declInit_location_refused S _ y _ target hl⟩
  | true =>
    refine .inr ⟨rfl, ?_⟩
    cases hi : σ.implicit S.isBase S.mapFree τ with
    | false => exact .inl ⟨rfl, infer_declInit_conversion_refused S _ y target hl inferred hi⟩
    | true => exact .inr ⟨rfl, _, infer_declInit S _ y target hl inferred hi⟩

/-- A canonical array table has no width row at its own reference root. -/
theorem array_rows_root_absent (rows : List (String × Nat)) :
    Semantics.lookupBy "" (rows.map fun (k, n) => ("[]" ++ k, n)) = none := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have ne : "" ≠ "[]" ++ row.1 := by
      intro h
      have hd := congrArg String.data h
      simp only [String.data_append, List.cons_append, List.nil_append] at hd
      cases hd
    simp only [List.map_cons, Semantics.lookupBy, if_neg ne, ih]

/-- Actual nested-array capture derives the output context from input child observations. -/
theorem capture_nested_array_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) {raw model canonical t τ}
    (w : ErasedWitness C S .storage raw model canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.array model))
      ((canonical.map fun (k,n) => ("[]" ++ k,n)).map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .alias (.array (.array model)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    RetainedContext locals1
      ((toString (Var.fresh "sp" next), .array .storage τ none) ::
        (x, .array .storage (.array .storage τ none) none) :: L) := by
  rw [capture_alias_index_zero_eq] at run
  cases fresh : checkFresh C ((x, .alias (.array (.array model)) rows) :: locals)
      (toString (Var.fresh "sp" next)) with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    have bindings := congrArg (fun z => z.1.2.1) eq
    dsimp only at bindings
    rw [← bindings]
    exact .cons _ (.storage C S (.array w)
      (RetainedRows.array_under (.array model) _ rows (array_rows_root_absent canonical) aligned))
      (.cons x (.storage C S (.array (.array w)) aligned) prior)

/-- Actual alias selection at any depth keeps the original spelling, context and memo. -/
theorem capture_alias_selected (locals : ECtx) (x : String) (R : RefTy)
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.alias R)) :
    captureExpr C (.name x) sc (locals, next) memo =
      .ok ((([], .name x), (locals, next)), memo) := by
  obtain ⟨sp, child⟩ := synth_name_selected_alias C locals x R found
  exact capture_name_reference C x locals sc next memo (.inl ⟨R, sp, child⟩)

/-- Actual map-free memory selection at any depth keeps both state layers unchanged. -/
theorem capture_mem_selected (locals : ECtx) (x : String) (R : RefTy)
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.mem R))
    (hm : (Ty.ref R).mapFree = true) :
    captureExpr C (.name x) sc (locals, next) memo =
      .ok ((([], .name x), (locals, next)), memo) := by
  obtain ⟨mp, child⟩ := synth_name_selected_mem C locals x R found hm
  exact capture_name_reference C x locals sc next memo (.inr ⟨R, mp, child⟩)

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
