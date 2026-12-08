import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.FixedDeclaration
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndexContext
import Solidity.Correctness.Lowering.Total.Decode.CaptureReferenceIndex
/-! Fixed primitive array reads recover their root width before attaching captured scalar metadata. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
variable (C : Contract) [FreshNames]
/-- The actual alias array head exposes its primitive element and original width table. -/
theorem alias_fixed_scalar_index_zero_path (x : String) (p : PrimTy) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthPath? C ((x, .alias (.fixed (.prim p) n) rows) :: locals)
      (.index (.name x) (.num 0)) = some (rows, "[]", .prim p) := by
  simp [widthPath?, Semantics.lookupBy]
/-- The scalar width uses the first original element row, including noncanonical widths. -/
theorem alias_fixed_scalar_index_zero_width (x : String) (p : PrimTy) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthIn C ((x, .alias (.fixed (.prim p) n) rows) :: locals)
      (.index (.name x) (.num 0)) = (Semantics.lookupBy "[]" rows).getD 256 := by
  change (((pathWidth? C ((x, .alias (.fixed (.prim p) n) rows) :: locals)
    (.index (.name x) (.num 0))).orElse (fun _ => some (.uint, 256))).map (·.2)).getD 256 = _
  unfold pathWidth?
  rw [alias_fixed_scalar_index_zero_path]
  rfl

/-- Exact primitive alias array capture derives width and metadata from the actual read. -/
theorem capture_alias_fixed_scalar_index_zero_eq (x : String) (p : PrimTy) (n : Nat) (hn : 0 < n)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo) :
    let ec : ECtx := (x, .alias (.fixed (.prim p) n) rows) :: locals
    let e := RawExpr.index (.name x) (.num 0)
    let y := toString (Var.fresh "se" next)
    captureExpr C e sc (ec, next) memo = (checkFresh C ec y).map (fun _ =>
      ((([.of ec.toNCtx (.declLocal p (.fresh "se" next)
        (some (.read (.index (.arr .fixed) (.alias .here) (.simple (.lit 0 (by decide)))))))], .name y),
        ((y, .val p ((Semantics.lookupBy "[]" rows).getD 256)
          (scalarShape C ec e)) :: ec, next + 1)), memo)) := by
  dsimp only
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth_alias_fixed_index_zero C x (.prim p) n hn rows locals, TExpr.toVal?]
  cases hf : (rawFnTyOfExpr? C ((x, .alias (.fixed (.prim p) n) rows) :: locals)
      (.index (.name x) (.num 0))).orElse
      (fun _ => fnTyOfExpr C ((x, .alias (.fixed (.prim p) n) rows) :: locals)
        (.index (.name x) (.num 0))) <;>
    cases hb : bytesOf? C ((x, .alias (.fixed (.prim p) n) rows) :: locals)
      (.index (.name x) (.num 0)) <;>
    cases ha : markOf? C ((x, .alias (.fixed (.prim p) n) rows) :: locals) "#address"
      (.index (.name x) (.num 0)) <;>
    cases he : markOf? C ((x, .alias (.fixed (.prim p) n) rows) :: locals) "#enum"
      (.index (.name x) (.num 0)) <;>
    cases fresh : checkFresh C ((x, .alias (.fixed (.prim p) n) rows) :: locals)
      (toString (Var.fresh "se" next)) <;>
    simp only [scalarShape, hf, hb, ha, he, List.forIn_cons, List.forIn_nil,
      bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, Except.bind,
      Except.pure, SuccessfulExpr.captureAs_run, fresh, Except.map,
      SuccessfulExpr.declareShape_run, ECtx.setShape, beq_self_eq_true, ↓reduceIte,
      alias_fixed_scalar_index_zero_width] <;> rfl

/-- The actual mem array head exposes its primitive element and original width table. -/
theorem mem_fixed_scalar_index_zero_path (x : String) (p : PrimTy) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthPath? C ((x, .mem (.fixed (.prim p) n) rows) :: locals)
      (.index (.name x) (.num 0)) = some (rows, "[]", .prim p) := by
  simp [widthPath?, Semantics.lookupBy]
/-- The scalar width uses the first original element row, including noncanonical widths. -/
theorem mem_fixed_scalar_index_zero_width (x : String) (p : PrimTy) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthIn C ((x, .mem (.fixed (.prim p) n) rows) :: locals)
      (.index (.name x) (.num 0)) = (Semantics.lookupBy "[]" rows).getD 256 := by
  change (((pathWidth? C ((x, .mem (.fixed (.prim p) n) rows) :: locals)
    (.index (.name x) (.num 0))).orElse (fun _ => some (.uint, 256))).map (·.2)).getD 256 = _
  unfold pathWidth?
  rw [mem_fixed_scalar_index_zero_path]
  rfl

/-- Exact primitive mem array capture derives width and metadata from the actual read. -/
theorem capture_mem_fixed_scalar_index_zero_eq (x : String) (p : PrimTy) (n : Nat) (hn : 0 < n)
    (rows : List (String × Nat)) (locals : ECtx) (sc : ElabScope)
    (next : Nat) (memo : CallMemo) :
    let ec : ECtx := (x, .mem (.fixed (.prim p) n) rows) :: locals
    let e := RawExpr.index (.name x) (.num 0)
    let y := toString (Var.fresh "se" next)
    captureExpr C e sc (ec, next) memo = (checkFresh C ec y).map (fun _ =>
      ((([.of ec.toNCtx (.declLocal p (.fresh "se" next)
        (some (.readMem (.index .fixed (.var .here rfl) (.simple (.lit 0 (by decide)))))))], .name y),
        ((y, .val p ((Semantics.lookupBy "[]" rows).getD 256)
          (scalarShape C ec e)) :: ec, next + 1)), memo)) := by
  dsimp only
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false, pure, bind,
    ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, StateT.get,
    ElabM.lift, StateT.lift, Except.bind, Except.pure, synth_mem_fixed_index_zero C x (.prim p) n hn rows locals rfl, TExpr.toVal?]
  cases hf : (rawFnTyOfExpr? C ((x, .mem (.fixed (.prim p) n) rows) :: locals)
      (.index (.name x) (.num 0))).orElse
      (fun _ => fnTyOfExpr C ((x, .mem (.fixed (.prim p) n) rows) :: locals)
        (.index (.name x) (.num 0))) <;>
    cases hb : bytesOf? C ((x, .mem (.fixed (.prim p) n) rows) :: locals)
      (.index (.name x) (.num 0)) <;>
    cases ha : markOf? C ((x, .mem (.fixed (.prim p) n) rows) :: locals) "#address"
      (.index (.name x) (.num 0)) <;>
    cases he : markOf? C ((x, .mem (.fixed (.prim p) n) rows) :: locals) "#enum"
      (.index (.name x) (.num 0)) <;>
    cases fresh : checkFresh C ((x, .mem (.fixed (.prim p) n) rows) :: locals)
      (toString (Var.fresh "se" next)) <;>
    simp only [scalarShape, hf, hb, ha, he, List.forIn_cons, List.forIn_nil,
      bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, Except.bind,
      Except.pure, SuccessfulExpr.captureAs_run, fresh, Except.map,
      SuccessfulExpr.declareShape_run, ECtx.setShape, beq_self_eq_true, ↓reduceIte,
      mem_fixed_scalar_index_zero_width] <;> rfl

/-- Fixed length changes bounds and typed paths, but not the selected scalar metadata. -/
theorem scalarShape_fixed_index (memory : Bool) (x : String) (p : PrimTy) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx) :
    scalarShape C ((x, if memory then .mem (.fixed (.prim p) n) rows else
      .alias (.fixed (.prim p) n) rows) :: locals) (.index (.name x) (.num 0)) =
    scalarShape C ((x, if memory then .mem (.array (.prim p)) rows else
      .alias (.array (.prim p)) rows) :: locals) (.index (.name x) (.num 0)) := by
  have raw (Γ : ECtx) := rawFnTyOfExpr?_other C Γ (.index (.name x) (.num 0))
    (by simp) (by simp) (by simp)
  have canon (Γ : ECtx) := fnTyOfExpr_other C Γ (.index (.name x) (.num 0))
    (by simp) (by simp) (by simp)
  cases memory <;>
    simp only [Bool.false_eq_true, ↓reduceIte, scalarShape, widthPath?, Semantics.lookupBy,
      bind, Option.bind, pure, raw, canon, extMember?, bytesOf?_index,
      bytesOf?_name, markOf?, Option.isSome_none, String.empty_append]

/-- The input fixed-array relation supplies all scalar observations, including narrow widths. -/
theorem retainedRows_fixed_scalar_index (memory : Bool) (x : String) (p : PrimTy) (n : Nat)
    (rows canonical : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.prim p) n)
      (canonical.map fun (k,b) => ("[]" ++ k,b)) rows) :
    RetainedRows (.prim p) canonical
      (("", (Semantics.lookupBy "[]" rows).getD 256) ::
        scalarShape C ((x, if memory then .mem (.fixed (.prim p) n) rows else
          .alias (.fixed (.prim p) n) rows) :: locals) (.index (.name x) (.num 0))) := by
  rw [scalarShape_fixed_index]
  exact retainedRows_scalar_index C memory x p rows canonical locals aligned

omit [FreshNames] in
private theorem fixed_scalar_map_locals {ec : ECtx} {y : String} {t : LocalTy}
    {next : Nat} {memo : CallMemo} {prog : SProg C} {out ec1 next1 memo1}
    (run : (checkFresh C ec y).map (fun _ =>
      (((prog, RawExpr.name y), ((y, t) :: ec, next + 1)), memo)) =
        .ok ((out, (ec1, next1)), memo1)) : ec1 = (y, t) :: ec := by
  cases fresh : checkFresh C ec y with
  | error err => simp only [fresh, Except.map] at run; cases run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    exact (congrArg (fun z => z.1.2.1) eq).symm

open Source (Syn STy Typed)

/-- A successful scalar fixed-array capture retains the exact parent length and element type.
The memory route also supports a calldata Source interpretation. -/
theorem capture_fixed_scalar_context (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (n : Nat) (hn : 0 < n) (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.prim p) n) (canonical.map fun (k,b) => ("[]" ++ k,b)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, if memory then .mem (.fixed (.prim p) n) rows else
        .alias (.fixed (.prim p) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    RetainedContext locals1
      ((toString (Var.fresh "se" next), τ) :: (x, .array loc τ (some n)) :: L) := by
  have input : RetainedBinding (if memory then .mem (.fixed (.prim p) n) rows else
      .alias (.fixed (.prim p) n) rows) (.array loc τ (some n)) := by
    cases memory with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
      cases hl
      exact .storage C S (.fixed n (arrayLen_positive_literal n hn) w) aligned
    | true => exact .memory C S loc hl (.fixed n (arrayLen_positive_literal n hn) w) aligned
  have bindings : locals1 =
      (toString (Var.fresh "se" next), .val p ((Semantics.lookupBy "[]" rows).getD 256)
        (scalarShape C ((x, if memory then .mem (.fixed (.prim p) n) rows else
          .alias (.fixed (.prim p) n) rows) :: locals) (.index (.name x) (.num 0)))) ::
      (x, if memory then .mem (.fixed (.prim p) n) rows else .alias (.fixed (.prim p) n) rows) :: locals := by
    cases memory with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
      rw [capture_alias_fixed_scalar_index_zero_eq C x p n hn] at run
      exact fixed_scalar_map_locals C run
    | true =>
      simp only [↓reduceIte] at run ⊢
      rw [capture_mem_fixed_scalar_index_zero_eq C x p n hn] at run
      exact fixed_scalar_map_locals C run
  rw [bindings]
  exact .cons _ (.scalar C S (w.primitive_location .memory)
    (retainedRows_fixed_scalar_index C memory x p n rows canonical locals aligned)) (.cons x input prior)

/-- The actual fixed-array child, capture context and scalar declaration share the supplied
Source interpretation. Target and child inference are derived; declaration guards remain exact. -/
theorem capture_fixed_scalar_declaration (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (n : Nat) (hn : 0 < n) (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.prim p) n) (canonical.map fun (k,b) => ("[]" ++ k,b)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, if memory then .mem (.fixed (.prim p) n) rows else
        .alias (.fixed (.prim p) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    let sourceLocals := (x, STy.array loc τ (some n)) :: L
    let child := Syn.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))
    let stmt := Syn.declVar (.varDecl t none y) (.some child)
    RetainedContext locals1 ((y, τ) :: sourceLocals) ∧
    (∃ d, Typed.infer (S.at sourceLocals) child = some ⟨τ, d⟩) ∧
    (∃ d, Typed.infer (S.at ((y, τ) :: sourceLocals)) (.ident y) = some ⟨τ, d⟩) ∧
    ((Source.locOK τ none true = false ∧
      Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
     (Source.locOK τ none true = true ∧
      ((τ.implicit S.isBase S.mapFree τ = false ∧
        Source.StmtD.inferSimple S (k := .body) sourceLocals stmt = none) ∨
       (τ.implicit S.isBase S.mapFree τ = true ∧
        ∃ d, Source.StmtD.inferSimple S (k := .body) sourceLocals stmt =
          some ⟨(y, τ) :: sourceLocals, d⟩)))) := by
  dsimp only
  refine ⟨capture_fixed_scalar_context C S L memory x n hn loc hl w rows locals aligned prior run,
    infer_fixed_head_zero S L x loc τ n hn,
    infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "se" next))).nodes.length, ?_⟩
  have target : t.ty S.env S.scope .memory = some τ := by
    simp only [Source.Syn.ty, (w.primitive_location .memory).source C]
  have h := fixed_head_zero_decl_resolution S L x (toString (Var.fresh "se" next))
    loc τ n hn t none
  simp only [Option.getD_none] at h
  rcases h with ⟨bad, _⟩ | ⟨σ, typed, result⟩
  · rw [target] at bad; cases bad
  · rw [target] at typed
    cases Option.some.inj typed
    exact result

/-- Every supported primitive kind has a successful scalar declaration, at every admitted
integer width. The input type witness and retained rows supply the interpretation;
no declaration guard or output correspondence is a premise. -/
theorem capture_fixed_primitive_declaration (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (n : Nat) (hn : 0 < n) (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    (k : ScalarKind) {raw canonical}
    (w : ErasedWitness C S loc raw (.prim k.prim) canonical (.elem k.elem) k.ty)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.prim k.prim) n)
      (canonical.map fun (key,bits) => ("[]" ++ key,bits)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, if memory then .mem (.fixed (.prim k.prim) n) rows else
        .alias (.fixed (.prim k.prim) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    let sourceLocals := (x, STy.array loc k.ty (some n)) :: L
    RetainedContext locals1 ((y, k.ty) :: sourceLocals) ∧
    ∃ d, Source.StmtD.inferSimple S (k := .body) sourceLocals
      (.declVar (.varDecl (.elem k.elem) none y)
        (.some (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))))) =
      some ⟨(y, k.ty) :: sourceLocals, d⟩ := by
  refine ⟨capture_fixed_scalar_context C S L memory x n hn loc hl w rows locals aligned prior run, ?_⟩
  obtain ⟨d, inferred⟩ := infer_fixed_head_zero S L x loc k.ty n hn
  exact k.infer_decl S _ _ inferred

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
