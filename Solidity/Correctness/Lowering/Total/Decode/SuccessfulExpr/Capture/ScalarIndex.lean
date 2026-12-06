import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Reference
/-! Primitive array reads recover their root width before attaching captured scalar metadata. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
variable (C : Contract) [FreshNames]
/-- The actual alias array head exposes its primitive element and original width table. -/
theorem alias_scalar_index_zero_path (x : String) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthPath? C ((x, .alias (.array (.prim p)) rows) :: locals)
      (.index (.name x) (.num 0)) = some (rows, "[]", .prim p) := by
  simp [widthPath?, Semantics.lookupBy]
/-- The scalar width uses the first original element row, including noncanonical widths. -/
theorem alias_scalar_index_zero_width (x : String) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthIn C ((x, .alias (.array (.prim p)) rows) :: locals)
      (.index (.name x) (.num 0)) = (Semantics.lookupBy "[]" rows).getD 256 := by
  change (((pathWidth? C ((x, .alias (.array (.prim p)) rows) :: locals)
    (.index (.name x) (.num 0))).orElse (fun _ => some (.uint, 256))).map (·.2)).getD 256 = _
  unfold pathWidth?
  rw [alias_scalar_index_zero_path]
  rfl

/-- Exact primitive alias array capture derives width and metadata from the actual read. -/
theorem capture_alias_scalar_index_zero_eq (x : String) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo) :
    let ec : ECtx := (x, .alias (.array (.prim p)) rows) :: locals
    let e := RawExpr.index (.name x) (.num 0)
    let y := toString (Var.fresh "se" next)
    captureExpr C e sc (ec, next) memo = (checkFresh C ec y).map (fun _ =>
      ((([.of ec.toNCtx (.declLocal p (.fresh "se" next)
        (some (.read (.index (.arr .dyn) (.alias .here) (.simple (.lit 0 (by decide)))))))], .name y),
        ((y, .val p ((Semantics.lookupBy "[]" rows).getD 256)
          (scalarShape C ec e)) :: ec, next + 1)), memo)) := by
  dsimp only
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth_alias_index_zero, TExpr.toVal?]
  cases hf : (rawFnTyOfExpr? C ((x, .alias (.array (.prim p)) rows) :: locals)
      (.index (.name x) (.num 0))).orElse
      (fun _ => fnTyOfExpr C ((x, .alias (.array (.prim p)) rows) :: locals)
        (.index (.name x) (.num 0))) <;>
    cases hb : bytesOf? C ((x, .alias (.array (.prim p)) rows) :: locals)
      (.index (.name x) (.num 0)) <;>
    cases ha : markOf? C ((x, .alias (.array (.prim p)) rows) :: locals) "#address"
      (.index (.name x) (.num 0)) <;>
    cases he : markOf? C ((x, .alias (.array (.prim p)) rows) :: locals) "#enum"
      (.index (.name x) (.num 0)) <;>
    cases fresh : checkFresh C ((x, .alias (.array (.prim p)) rows) :: locals)
      (toString (Var.fresh "se" next)) <;>
    simp only [scalarShape, hf, hb, ha, he, List.forIn_cons, List.forIn_nil,
      bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, Except.bind,
      Except.pure, SuccessfulExpr.captureAs_run, fresh, Except.map,
      SuccessfulExpr.declareShape_run, ECtx.setShape, beq_self_eq_true, ↓reduceIte,
      alias_scalar_index_zero_width] <;> rfl

/-- The actual mem array head exposes its primitive element and original width table. -/
theorem mem_scalar_index_zero_path (x : String) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthPath? C ((x, .mem (.array (.prim p)) rows) :: locals)
      (.index (.name x) (.num 0)) = some (rows, "[]", .prim p) := by
  simp [widthPath?, Semantics.lookupBy]
/-- The scalar width uses the first original element row, including noncanonical widths. -/
theorem mem_scalar_index_zero_width (x : String) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthIn C ((x, .mem (.array (.prim p)) rows) :: locals)
      (.index (.name x) (.num 0)) = (Semantics.lookupBy "[]" rows).getD 256 := by
  change (((pathWidth? C ((x, .mem (.array (.prim p)) rows) :: locals)
    (.index (.name x) (.num 0))).orElse (fun _ => some (.uint, 256))).map (·.2)).getD 256 = _
  unfold pathWidth?
  rw [mem_scalar_index_zero_path]
  rfl

/-- Exact primitive mem array capture derives width and metadata from the actual read. -/
theorem capture_mem_scalar_index_zero_eq (x : String) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo) :
    let ec : ECtx := (x, .mem (.array (.prim p)) rows) :: locals
    let e := RawExpr.index (.name x) (.num 0)
    let y := toString (Var.fresh "se" next)
    captureExpr C e sc (ec, next) memo = (checkFresh C ec y).map (fun _ =>
      ((([.of ec.toNCtx (.declLocal p (.fresh "se" next)
        (some (.readMem (.index .dyn (.var .here rfl) (.simple (.lit 0 (by decide)))))))], .name y),
        ((y, .val p ((Semantics.lookupBy "[]" rows).getD 256)
          (scalarShape C ec e)) :: ec, next + 1)), memo)) := by
  dsimp only
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth_mem_index_zero C x (.prim p) rows locals rfl, TExpr.toVal?]
  cases hf : (rawFnTyOfExpr? C ((x, .mem (.array (.prim p)) rows) :: locals)
      (.index (.name x) (.num 0))).orElse
      (fun _ => fnTyOfExpr C ((x, .mem (.array (.prim p)) rows) :: locals)
        (.index (.name x) (.num 0))) <;>
    cases hb : bytesOf? C ((x, .mem (.array (.prim p)) rows) :: locals)
      (.index (.name x) (.num 0)) <;>
    cases ha : markOf? C ((x, .mem (.array (.prim p)) rows) :: locals) "#address"
      (.index (.name x) (.num 0)) <;>
    cases he : markOf? C ((x, .mem (.array (.prim p)) rows) :: locals) "#enum"
      (.index (.name x) (.num 0)) <;>
    cases fresh : checkFresh C ((x, .mem (.array (.prim p)) rows) :: locals)
      (toString (Var.fresh "se" next)) <;>
    simp only [scalarShape, hf, hb, ha, he, List.forIn_cons, List.forIn_nil,
      bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, Except.bind,
      Except.pure, SuccessfulExpr.captureAs_run, fresh, Except.map,
      SuccessfulExpr.declareShape_run, ECtx.setShape, beq_self_eq_true, ↓reduceIte,
      mem_scalar_index_zero_width] <;> rfl

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
