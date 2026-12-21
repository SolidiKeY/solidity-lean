import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndex
/-! Tuple-component preparation with an explicit identity callback; no full-hoisting claim. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- Direct tuple capture refuses every component list, independently of its children. -/
theorem capture_tuple_refused (es : List RawExpr) (sc : ElabScope) (locals : ECtx)
    (next : Nat) (memo : CallMemo) :
    captureExpr C (.tuple es) sc (locals, next) memo =
      .error "a tuple is the right-hand side of a tuple assignment or of a `return`" := by
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth]

/-- Preparing two components with the identity callback captures the actual index once.
Its failure precedes the Boolean component; program, state and memo are preserved exactly. -/
theorem hoist_index_bool_capture_eq (x : String) (b : Bool) (sc : ElabScope)
    (locals : ECtx) (next : Nat) (memo : CallMemo) :
    hoistArgsWith C (fun e => pure ([], e)) [.index (.name x) (.num 0), .bool b]
      sc (locals, next) memo =
    (captureExpr C (.index (.name x) (.num 0)) sc (locals, next) memo).map
      (fun z => (((z.1.1.1, [z.1.1.2, .bool b]), z.1.2), z.2)) := by
  cases hc : captureExpr C (.index (.name x) (.num 0)) sc (locals, next) memo with
  | error err =>
    simp [hoistArgsWith, captureBefore, ctx, bind, pure, read, get, getThe,
      MonadReader.read, readThe, MonadReaderOf.read, MonadStateOf.get, ReaderT.bind, StateT.bind,
      ReaderT.read, StateT.get, ReaderT.pure, StateT.pure, liftM,
      monadLift, MonadLift.monadLift, Except.pure, Except.bind, Except.map, hc]
  | ok z =>
    rcases z with ⟨⟨⟨prog, e⟩, ⟨locals1, next1⟩⟩, memo1⟩
    simp [hoistArgsWith, captureBefore, ctx, bind, pure, read, get, getThe,
      MonadReader.read, readThe, MonadReaderOf.read, MonadStateOf.get, ReaderT.bind, StateT.bind,
      ReaderT.read, StateT.get, ReaderT.pure, StateT.pure, liftM,
      monadLift, MonadLift.monadLift, Except.pure, Except.bind, Except.map, hc]

/-- The actual alias scalar read supplies the first prepared tuple component. -/
theorem hoist_alias_scalar_index_bool_eq (x : String) (b : Bool) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo) :
    let ec : ECtx := (x, .alias (.array (.prim p)) rows) :: locals
    let e := RawExpr.index (.name x) (.num 0)
    let y := toString (Var.fresh "se" next)
    hoistArgsWith C (fun e => pure ([], e)) [e, .bool b] sc (ec, next) memo =
      (checkFresh C ec y).map (fun _ =>
        ((([.of ec.toNCtx (.declLocal p (.fresh "se" next)
          (some (.read (.index (.arr .dyn) (.alias .here) (.simple (.lit 0 (by decide)))))))], [.name y, .bool b]),
          ((y, .val p ((Semantics.lookupBy "[]" rows).getD 256)
            (scalarShape C ec e)) :: ec, next + 1)), memo)) := by
  dsimp only
  rw [hoist_index_bool_capture_eq, capture_alias_scalar_index_zero_eq]
  cases checkFresh C ((x, .alias (.array (.prim p)) rows) :: locals)
    (toString (Var.fresh "se" next)) <;> rfl

/-- The actual mem scalar read supplies the first prepared tuple component. -/
theorem hoist_mem_scalar_index_bool_eq (x : String) (b : Bool) (p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo) :
    let ec : ECtx := (x, .mem (.array (.prim p)) rows) :: locals
    let e := RawExpr.index (.name x) (.num 0)
    let y := toString (Var.fresh "se" next)
    hoistArgsWith C (fun e => pure ([], e)) [e, .bool b] sc (ec, next) memo =
      (checkFresh C ec y).map (fun _ =>
        ((([.of ec.toNCtx (.declLocal p (.fresh "se" next)
          (some (.readMem (.index .dyn (.var .here rfl) (.simple (.lit 0 (by decide)))))))], [.name y, .bool b]),
          ((y, .val p ((Semantics.lookupBy "[]" rows).getD 256)
            (scalarShape C ec e)) :: ec, next + 1)), memo)) := by
  dsimp only
  rw [hoist_index_bool_capture_eq, capture_mem_scalar_index_zero_eq]
  cases checkFresh C ((x, .mem (.array (.prim p)) rows) :: locals)
    (toString (Var.fresh "se" next)) <;> rfl

/-- Actual fresh-head and Boolean inference give the tuple's mobile component types. -/
theorem infer_head_bool_tupleN (S : Source.Ctx) (L : List (String × STy))
    (y : String) (τ : STy) (b : Bool) (fuel : Nat) :
    ∃ d, Typed.inferN (fuel + 3) (S.at ((y, τ) :: L))
      (.tuple (.some (.ident y)) (.cons (.some (.lit (.bool b))) .nil)) =
        some ⟨.tuple [τ.mobile, .bool], d⟩ := by
  obtain ⟨dy, hy⟩ := infer_capture S L y τ (fuel + 1)
  have slots : ∃ ds, Source.TypedSlots.inferN (fuel + 2) (S.at ((y, τ) :: L))
      (.cons (.some (.lit (.bool b))) .nil) = some ⟨[STy.bool], ds⟩ := by
    exact ⟨_, rfl⟩
  obtain ⟨ds, hs⟩ := slots
  exact ⟨_, SuccessfulExpr.inferN_tuple hy hs⟩
/-- The original index and Boolean components infer directly from the supplied array head. -/
theorem infer_array_index_bool_tupleN (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (τ : STy) (b : Bool) (fuel : Nat) :
    ∃ d, Typed.inferN (fuel + 3) (S.at ((x, .array loc τ none) :: L))
      (.tuple (.some (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))))
        (.cons (.some (.lit (.bool b))) .nil)) = some ⟨.tuple [τ.mobile, .bool], d⟩ := by
  obtain ⟨dy, hy⟩ := infer_array_head_zeroN S L x loc τ fuel
  have slots : ∃ ds, Source.TypedSlots.inferN (fuel + 2)
      (S.at ((x, .array loc τ none) :: L)) (.cons (.some (.lit (.bool b))) .nil) =
        some ⟨[STy.bool], ds⟩ := by exact ⟨_, rfl⟩
  obtain ⟨ds, hs⟩ := slots
  exact ⟨_, SuccessfulExpr.inferN_tuple hy hs⟩
/-- Ordinary inference reads both prepared tuple components from the actual fresh head. -/
theorem infer_head_bool_tuple (S : Source.Ctx) (L : List (String × STy))
    (y : String) (τ : STy) (b : Bool) :
    ∃ d, Typed.infer (S.at ((y, τ) :: L))
      (.tuple (.some (.ident y)) (.cons (.some (.lit (.bool b))) .nil)) =
        some ⟨.tuple [τ.mobile, .bool], d⟩ :=
  infer_head_bool_tupleN S L y τ b 5
/-- Ordinary inference derives the original index-and-Boolean tuple from its array head. -/
theorem infer_array_index_bool_tuple (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (τ : STy) (b : Bool) :
    ∃ d, Typed.infer (S.at ((x, .array loc τ none) :: L))
      (.tuple (.some (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))))
        (.cons (.some (.lit (.bool b))) .nil)) = some ⟨.tuple [τ.mobile, .bool], d⟩ :=
  infer_array_index_bool_tupleN S L x loc τ b 8
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
