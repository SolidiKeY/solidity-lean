import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.MemoryIndex
/-! Fixed-array capture keeps actual bounds, mapping and fresh-name refusal precedence. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
variable (C : Contract) [FreshNames]
/-- Positive-length fixed indexing derives the actual typed child. -/
theorem synth_alias_fixed_index_zero (x : String) (E : Ty) (n : Nat) (hn : 0 < n)
    (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx ((x, .alias (.fixed E n) rows) :: locals))
      (.index (.name x) (.num 0)) =
      .ok (.path E (.loc (.index (.arr .fixed) (.alias .here)
        (.simple (.lit 0 (by decide)))))) := by
  rw [synth]
  simp only [synth_alias_cons, bind, Except.bind]
  have hnot : ¬ n ≤ 0 := by omega
  simp only [hnot, ↓reduceIte]
  rw [check]
  rfl

/-- Positive-length fixed indexing derives the actual typed child. -/
theorem synth_mem_fixed_index_zero (x : String) (E : Ty) (n : Nat) (hn : 0 < n)
    (rows : List (String × Nat)) (locals : ECtx)
    (hm : (Ty.ref (.fixed E n)).mapFree = true) :
    synth C (ECtx.toNCtx ((x, .mem (.fixed E n) rows) :: locals))
      (.index (.name x) (.num 0)) =
      .ok (.mpath E (.loc (.index .fixed (.var .here hm)
        (.simple (.lit 0 (by decide)))))) := by
  rw [synth]
  simp only [synth_mem_cons C x (.fixed E n) rows locals hm, bind, Except.bind]
  have hnot : ¬ n ≤ 0 := by omega
  simp only [hnot, ↓reduceIte]
  rw [check]
  rfl
/-- Fixed reference indexing rebases the original rows. -/
theorem alias_fixed_index_zero_shape (x : String) (R : RefTy) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx) :
    exprShape C ((x, .alias (.fixed (.ref R) n) rows) :: locals)
      (.index (.name x) (.num 0)) = shapeUnder rows "[]" := by
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy]

/-- Exact storage-index capture, retaining arbitrary metadata, state and freshness refusal. -/
theorem capture_alias_fixed_index_zero_eq (x : String) (R : RefTy) (n : Nat) (hn : 0 < n)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo) :
    let ec : ECtx := (x, .alias (.fixed (.ref R) n) rows) :: locals
    let y := toString (Var.fresh "sp" next)
    captureExpr C (.index (.name x) (.num 0)) sc (ec, next) memo =
      (checkFresh C ec y).map (fun _ =>
        ((([.of ec.toNCtx (.declStorage R (.fresh "sp" next)
          (some (.path (.loc (.index (.arr .fixed) (.alias .here)
            (.simple (.lit 0 (by decide))))))))], .name y),
          ((y, .alias R (shapeUnder rows "[]")) :: ec, next + 1)), memo)) := by
  dsimp only
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth_alias_fixed_index_zero C x (.ref R) n hn rows locals]
  cases fresh : checkFresh C ((x, .alias (.fixed (.ref R) n) rows) :: locals)
      (toString (Var.fresh "sp" next)) <;>
    simp only [SuccessfulExpr.captureRef_run, SuccessfulExpr.captureAs_run,
      alias_fixed_index_zero_shape C x R n, LocalTy.withShape, fresh, Except.map, Except.bind,
      pure, ReaderT.pure, StateT.pure, Except.pure] <;> rfl

/-- Fixed reference indexing rebases the original rows. -/
theorem mem_fixed_index_zero_shape (x : String) (R : RefTy) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx) :
    exprShape C ((x, .mem (.fixed (.ref R) n) rows) :: locals)
      (.index (.name x) (.num 0)) = shapeUnder rows "[]" := by
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy]

/-- Exact memory-index capture preserves all rows selected by rebasing and the memo. -/
theorem capture_mem_fixed_index_zero_eq (x : String) (R : RefTy) (n : Nat) (hn : 0 < n)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo)
    (hm : (Ty.ref (.fixed (.ref R) n)).mapFree = true) :
    let ec : ECtx := (x, .mem (.fixed (.ref R) n) rows) :: locals
    let y := toString (Var.fresh "mv" next)
    let mp : MPath C ec.toNCtx.ctx (.ref R) :=
      .loc (.index .fixed (.var .here hm) (.simple (.lit 0 (by decide))))
    captureExpr C (.index (.name x) (.num 0)) sc (ec, next) memo =
      (checkFresh C ec y).map (fun _ =>
        ((([.of ec.toNCtx (.declMem R (.fresh "mv" next)
          (some (.alias mp)) rfl mp.mapFree)], .name y),
          ((y, .mem R (shapeUnder rows "[]")) :: ec, next + 1)), memo)) := by
  dsimp only
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth_mem_fixed_index_zero C x (.ref R) n hn rows locals hm]
  cases fresh : checkFresh C ((x, .mem (.fixed (.ref R) n) rows) :: locals)
      (toString (Var.fresh "mv" next)) <;>
    simp only [SuccessfulExpr.captureRef_run, SuccessfulExpr.captureAs_run,
      mem_fixed_index_zero_shape C x R n, LocalTy.withShape, fresh, Except.map, Except.bind,
      pure, ReaderT.pure, StateT.pure, Except.pure] <;> rfl

private theorem index_capture_error (x : String) (binding : LocalTy) (locals : ECtx)
    (sc : ElabScope) (next : Nat) (memo : CallMemo) (err : String)
    (hs : synth C (ECtx.toNCtx ((x, binding) :: locals)) (.index (.name x) (.num 0)) = .error err) :
    captureExpr C (.index (.name x) (.num 0)) sc (((x, binding) :: locals), next) memo = .error err := by
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, hs]

/-- A zero-length storage array refuses literal zero before allocating a capture. -/
theorem capture_alias_fixed_zero_refused (x : String) (E : Ty) (rows) (locals : ECtx)
    (sc : ElabScope) (next : Nat) (memo : CallMemo) :
    captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .alias (.fixed E 0) rows) :: locals), next) memo =
      .error "index 0 out of bounds of a length-0 array" := by
  apply index_capture_error
  rw [synth]
  simp only [synth_alias_cons, bind, Except.bind]
  rfl

/-- A map-free zero-length memory array refuses its literal index. -/
theorem capture_mem_fixed_zero_refused (x : String) (E : Ty) (rows) (locals : ECtx)
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    (hm : (Ty.ref (.fixed E 0)).mapFree = true) :
    captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.fixed E 0) rows) :: locals), next) memo =
      .error "index 0 out of bounds of a length-0 array" := by
  apply index_capture_error
  rw [synth]
  simp only [synth_mem_cons C x (.fixed E 0) rows locals hm, bind, Except.bind]
  rfl

/-- Mapping refusal precedes the fixed-array bounds test, even at length zero. -/
theorem capture_mem_fixed_mapping_refused (x : String) (E : Ty) (n : Nat) (rows) (locals : ECtx)
    (sc : ElabScope) (next : Nat) (memo : CallMemo)
    (hm : (Ty.ref (.fixed E n)).mapFree = false) :
    captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.fixed E n) rows) :: locals), next) memo =
      .error s!"{x} is a memory local of a type that holds a mapping" := by
  apply index_capture_error
  rw [synth]
  simp only [synth_mem_cons_refused C x (.fixed E n) rows locals hm, bind, Except.bind]
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
