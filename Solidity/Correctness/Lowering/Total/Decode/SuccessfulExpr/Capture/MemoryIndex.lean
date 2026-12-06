import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Reference
/-! Exact memory-array capture transitions, including mapping and freshness refusals. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
variable (C : Contract) [FreshNames]

/-- Memory indexing rebases the original metadata before allocating a slot. -/
theorem mem_index_zero_shape (x : String) (R : RefTy)
    (rows : List (String × Nat)) (locals : ECtx) :
    exprShape C ((x, .mem (.array (.ref R)) rows) :: locals)
      (.index (.name x) (.num 0)) = shapeUnder rows "[]" := by
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy]

/-- Exact memory-index capture preserves all rows selected by rebasing and the memo. -/
theorem capture_mem_index_zero_eq (x : String) (R : RefTy)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo)
    (hm : (Ty.ref (.array (.ref R))).mapFree = true) :
    let ec : ECtx := (x, .mem (.array (.ref R)) rows) :: locals
    let y := toString (Var.fresh "mv" next)
    let mp : MPath C ec.toNCtx.ctx (.ref R) :=
      .loc (.index .dyn (.var .here hm) (.simple (.lit 0 (by decide))))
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
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth_mem_index_zero C x (.ref R) rows locals hm]
  cases fresh : checkFresh C ((x, .mem (.array (.ref R)) rows) :: locals)
      (toString (Var.fresh "mv" next)) <;>
    simp only [SuccessfulExpr.captureRef_run, SuccessfulExpr.captureAs_run,
      mem_index_zero_shape, LocalTy.withShape, fresh, Except.map, Except.bind,
      pure, ReaderT.pure, StateT.pure, Except.pure] <;> rfl

/-- A mapping-bearing memory array is rejected while synthesizing its head. -/
theorem synth_mem_index_zero_refused (x : String) (E : Ty)
    (rows : List (String × Nat)) (locals : ECtx)
    (hm : (Ty.ref (.array E)).mapFree = false) :
    synth C (ECtx.toNCtx ((x, .mem (.array E) rows) :: locals))
      (.index (.name x) (.num 0)) =
      .error s!"{x} is a memory local of a type that holds a mapping" := by
  rw [synth]
  simp only [synth_mem_cons_refused C x (.array E) rows locals hm, bind, Except.bind]

/-- Unlike a name, indexing cannot bypass synthesis through canonical fresh spelling. -/
theorem capture_mem_index_zero_refused (x : String) (E : Ty)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo)
    (hm : (Ty.ref (.array E)).mapFree = false) :
    captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.array E) rows) :: locals), next) memo =
      .error s!"{x} is a memory local of a type that holds a mapping" := by
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure,
    synth_mem_index_zero_refused C x E rows locals hm]

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
