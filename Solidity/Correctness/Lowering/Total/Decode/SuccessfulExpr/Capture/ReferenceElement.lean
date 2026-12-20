import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.SelfConversion
/-!
Actual capture of `x[0]` for a dynamic array whose element is any witnessed reference type
(struct, `bytes`, `string`, dynamic or fixed array, and in storage a mapping), not only an
array of arrays: retained context, slot read and accepted Source declaration. The element
witness, the input rows and the input context stay inputs. Any index `x[k]` has its retained
context, in storage (`capture_reference_index_context`) and memory or calldata
(`capture_mem_reference_index_context`): kept or a fresh slot; its Source declaration needs the
index's own child inference. A storage mapping with a reference value has the same at any key
(`capture_mapping_index_context`, through `RetainedRows.mapping_under`), and with `bytes`/`string`
keys erased to a hash (`capture_hashed_mapping_index_context`). A struct member `x.f` of reference type has the same in storage and memory
(`capture_struct_member_context`, `capture_mem_struct_member_context`), with the member's witness
and `structWidths` rows as inputs. Fixed-length heads have the same at any in-bounds index
(`capture_fixed_index_context`, `capture_mem_fixed_index_context`). A state variable head
(`capture_state_index_context`) has the same, its element rows read from the contract's `widths`.
A reference-typed member of a state struct has the same (`capture_state_member_context`).
In all of these the kept branch never occurs (`element_capture_emits`).
-/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

omit [FreshNames] in
private theorem prefixed_root_absent (pre : String) (nonempty : pre.data ≠ [])
    (rows : List (String × Nat)) :
    Semantics.lookupBy "" (rows.map fun (k, n) => (pre ++ k, n)) = none := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have ne : "" ≠ pre ++ row.1 := by
      intro h
      have hd := congrArg String.data h
      simp only [String.data_append] at hd
      exact nonempty (List.append_eq_nil_iff.mp hd.symm).1
    simp only [List.map_cons, Semantics.lookupBy, if_neg ne, ih]

omit [FreshNames] in
/-- The canonical rows of a reference model carry no width row at their own root. -/
theorem ErasedWitness.reference_root_absent {S loc raw R canonical t τ}
    (h : ErasedWitness C S loc raw (.ref R) canonical t τ) :
    Semantics.lookupBy "" canonical = none := by
  have mapped (kw ws : List (String × Nat)) : Semantics.lookupBy ""
      (kw.map (fun (k, n) => ("{}" ++ k, n)) ++ ws.map fun (k, n) => ("[]" ++ k, n)) = none := by
    rw [RawTypeAgreement.lookupBy_append, prefixed_root_absent "{}" (by decide),
      prefixed_root_absent "[]" (by decide)]
    rfl
  have hashed (ws : List (String × Nat)) : Semantics.lookupBy ""
      (hashKeyRows ++ ws.map fun (k, n) => ("[]" ++ k, n)) = none := by
    rw [RawTypeAgreement.lookupBy_append, prefixed_root_absent "[]" (by decide)]
    rfl
  cases h with
  | existing h =>
    cases h with
    | atom _ shape _ => cases shape <;> rfl
    | structureType => rfl
    | array | fixed => exact prefixed_root_absent "[]" (by decide) _
    | mapping => exact mapped _ _
    | bytesMapping | stringMapping => exact hashed _
  | udvt _ _ _ _ _ _ shape _ => cases shape <;> rfl
  | array | fixed => exact prefixed_root_absent "[]" (by decide) _
  | mapping => exact mapped _ _
  | bytesMapping | stringMapping => exact hashed _

/-- Actual storage capture of the first element of `x : E[] storage` for a witnessed
reference element type `E`. -/
theorem capture_reference_element_accepted (S : Source.Ctx) (L : List (String × STy))
    (x : String) {raw R canonical t τ}
    (w : ErasedWitness C S .storage raw (.ref R) canonical t τ) (reference : τ.isRef = true)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.ref R)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .alias (.array (.ref R)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    Accepted S locals1 ((x, .array .storage τ none) :: L)
      (toString (Var.fresh "sp" next)) t (some .storage) (headZero x) τ := by
  obtain ⟨d, child⟩ := infer_array_head_zero S L x .storage τ
  refine ⟨?_, infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "sp" next))).nodes.length,
    w.infer_reference_decl C reference _ _ child⟩
  rw [capture_alias_index_zero_eq] at run
  cases fresh : checkFresh C ((x, .alias (.array (.ref R)) rows) :: locals)
      (toString (Var.fresh "sp" next)) with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    have bindings := congrArg (fun z => z.1.2.1) eq
    dsimp only at bindings
    rw [← bindings]
    exact .cons _ (.storage C S w
      (RetainedRows.array_under (.ref R) _ rows (w.reference_root_absent C) aligned))
      (.cons x (.storage C S (.array w) aligned) prior)

/-- The memory and calldata counterpart; the run itself excludes a mapping-bearing element. -/
theorem capture_mem_reference_element_accepted (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (hl : loc = .memory ∨ loc = .calldata)
    {raw R canonical t τ} (w : ErasedWitness C S loc raw (.ref R) canonical t τ)
    (reference : τ.isRef = true) (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.ref R)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.array (.ref R)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    Accepted S locals1 ((x, .array loc τ none) :: L)
      (toString (Var.fresh "mv" next)) t (some loc) (headZero x) τ := by
  obtain ⟨d, child⟩ := infer_array_head_zero S L x loc τ
  refine ⟨?_, infer_capture S _ _ _ (Syn.ident (toString (Var.fresh "mv" next))).nodes.length,
    w.infer_reference_decl C reference _ _ child⟩
  have hm := capture_mem_index_zero_mapFree C x (.ref R) rows locals run
  rw [capture_mem_index_zero_eq C x R rows locals sc next memo hm] at run
  cases fresh : checkFresh C ((x, .mem (.array (.ref R)) rows) :: locals)
      (toString (Var.fresh "mv" next)) with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    have bindings := congrArg (fun z => z.1.2.1) eq
    dsimp only at bindings
    rw [← bindings]
    exact .cons _ (.memory C S loc hl w
      (RetainedRows.array_under (.ref R) _ rows (w.reference_root_absent C) aligned))
      (.cons x (.memory C S loc hl (.array w) aligned) prior)
/-- Any index into a storage reference-array head synthesizes a storage path to the element. -/
private theorem synth_alias_index (x : String) (R : RefTy) (rows : List (String × Nat))
    (locals : ECtx) (k : RawExpr) {t : TExpr C (ECtx.toNCtx ((x, .alias (.array (.ref R)) rows) ::
      locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .alias (.array (.ref R)) rows) :: locals))
      (.index (.name x) k) = .ok t) :
    ∃ sp, t = .path (.ref R) sp := by
  rw [synth, synth_alias_cons] at hs
  simp only [bind, Except.bind] at hs
  split at hs
  · cases hs
  · cases hs; exact ⟨_, rfl⟩

/-- Indexing a reference-array head at any index rebases its original rows. -/
theorem alias_index_shape (x : String) (R : RefTy) (rows : List (String × Nat))
    (locals : ECtx) (k : RawExpr) :
    exprShape C ((x, .alias (.array (.ref R)) rows) :: locals) (.index (.name x) k) =
      shapeUnder rows "[]" := by
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy]

/-- Storage capture of `x[k]` for any index `k` into `x : E[] storage` with a witnessed reference
element type `E`: the memo is unchanged, and the run either keeps the expression or binds a
fresh `sp` slot whose retained context extends the input one. Only the run, the element
witness, the input rows and the input context are premises; Source inference of `k` is not
treated (it is the index family's child). -/
theorem capture_reference_index_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (k : RawExpr) {raw R canonical t τ}
    (w : ErasedWitness C S .storage raw (.ref R) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.ref R)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc
      (((x, .alias (.array (.ref R)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧ locals1 = (x, .alias (.array (.ref R)) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .array .storage τ none) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesis : ∃ sp, synth C (ECtx.toNCtx ((x, .alias (.array (.ref R)) rows) :: locals))
      (.index (.name x) k) = .ok (.path (.ref R) sp) := by
    cases hs : synth C (ECtx.toNCtx ((x, .alias (.array (.ref R)) rows) :: locals))
        (.index (.name x) k) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      obtain ⟨sp, rfl⟩ := synth_alias_index C x R rows locals k hs
      exact ⟨sp, rfl⟩
  obtain ⟨sp, hs⟩ := synthesis
  rcases outcome.storage_shape C hs with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, alias_index_shape]
    exact .cons _ (.storage C S w
      (RetainedRows.array_under (.ref R) _ rows (w.reference_root_absent C) aligned))
      (.cons x (.storage C S (.array w) aligned) prior)

/-- Any index into a memory reference-array head synthesizes a memory path to the element. -/
private theorem synth_mem_index (x : String) (R : RefTy) (rows : List (String × Nat))
    (locals : ECtx) (k : RawExpr) {t : TExpr C (ECtx.toNCtx ((x, .mem (.array (.ref R)) rows) ::
      locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .mem (.array (.ref R)) rows) :: locals))
      (.index (.name x) k) = .ok t) :
    ∃ mp, t = .mpath (.ref R) mp := by
  cases hm : (Ty.ref (.array (.ref R))).mapFree
  · rw [synth, synth_mem_cons_refused C x _ rows locals hm] at hs
    cases hs
  · rw [synth, synth_mem_cons C x _ rows locals hm] at hs
    simp only [bind, Except.bind] at hs
    split at hs
    · cases hs
    · cases hs; exact ⟨_, rfl⟩

/-- Indexing a memory reference-array head at any index rebases its original rows. -/
theorem mem_index_shape (x : String) (R : RefTy) (rows : List (String × Nat))
    (locals : ECtx) (k : RawExpr) :
    exprShape C ((x, .mem (.array (.ref R)) rows) :: locals) (.index (.name x) k) =
      shapeUnder rows "[]" := by
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy]

/-- The memory and calldata counterpart of `capture_reference_index_context`: `x[k]` for any
index into `x : E[] memory` (or calldata) with a witnessed reference element type `E`. -/
theorem capture_mem_reference_index_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (k : RawExpr) (loc : Source.DataLoc) (hl : loc = .memory ∨ loc = .calldata)
    {raw R canonical t τ} (w : ErasedWitness C S loc raw (.ref R) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.ref R)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc
      (((x, .mem (.array (.ref R)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧ locals1 = (x, .mem (.array (.ref R)) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .array loc τ none) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesis : ∃ mp, synth C (ECtx.toNCtx ((x, .mem (.array (.ref R)) rows) :: locals))
      (.index (.name x) k) = .ok (.mpath (.ref R) mp) := by
    cases hs : synth C (ECtx.toNCtx ((x, .mem (.array (.ref R)) rows) :: locals))
        (.index (.name x) k) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      obtain ⟨mp, rfl⟩ := synth_mem_index C x R rows locals k hs
      exact ⟨mp, rfl⟩
  obtain ⟨mp, hs⟩ := synthesis
  rcases outcome.memory_shape C hs with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, mem_index_shape]
    exact .cons _ (.memory C S loc hl w
      (RetainedRows.array_under (.ref R) _ rows (w.reference_root_absent C) aligned))
      (.cons x (.memory C S loc hl (.array w) aligned) prior)

/-- Any key into a storage mapping head with a reference value synthesizes a storage path. -/
private theorem synth_mapping_index (x : String) (p : PrimTy) (R : RefTy)
    (rows : List (String × Nat)) (locals : ECtx) (k : RawExpr)
    {t : TExpr C (ECtx.toNCtx ((x, .alias (.mapping p (.ref R)) rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .alias (.mapping p (.ref R)) rows) :: locals))
      (.index (.name x) k) = .ok t) :
    ∃ sp, t = .path (.ref R) sp := by
  rw [synth, synth_alias_cons] at hs
  simp only [bind, Except.bind] at hs
  split at hs
  · cases hs
  · cases hs; exact ⟨_, rfl⟩

/-- Indexing a mapping head with a reference value at any key rebases its value rows. -/
theorem mapping_index_shape (x : String) (p : PrimTy) (R : RefTy) (rows : List (String × Nat))
    (locals : ECtx) (k : RawExpr) :
    exprShape C ((x, .alias (.mapping p (.ref R)) rows) :: locals) (.index (.name x) k) =
      shapeUnder rows "[]" := by
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy]

/-- Storage capture of `m[k]` for any key `k` into a local `mapping(K => E) storage m` with a
witnessed key and a witnessed reference value type `E`: the memo is unchanged, and the run either
keeps the expression or binds a fresh slot whose retained context extends the input one
(`RetainedRows.mapping_under`). Keys of type `bytes` or `string` (hashed key rows) and Source
inference of `k` are not treated. -/
theorem capture_mapping_index_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (k : RawExpr) {key p kw kt κ raw R canonical t τ}
    (keyShape : ErasedWitness C S .memory key (.prim p) kw (keyTypeSyntax kt) κ)
    (keyTyped : S.env.keyTy S.scope kt = some κ)
    (w : ErasedWitness C S .storage raw (.ref R) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.ref (.mapping p (.ref R)))
      ((kw.map fun (k, n) => ("{}" ++ k, n)) ++ canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc
      (((x, .alias (.mapping p (.ref R)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧
          locals1 = (x, .alias (.mapping p (.ref R)) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .mapping κ τ) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesis : ∃ sp, synth C (ECtx.toNCtx ((x, .alias (.mapping p (.ref R)) rows) :: locals))
      (.index (.name x) k) = .ok (.path (.ref R) sp) := by
    cases hs : synth C (ECtx.toNCtx ((x, .alias (.mapping p (.ref R)) rows) :: locals))
        (.index (.name x) k) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      obtain ⟨sp, rfl⟩ := synth_mapping_index C x p R rows locals k hs
      exact ⟨sp, rfl⟩
  obtain ⟨sp, hs⟩ := synthesis
  rcases outcome.storage_shape C hs with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, mapping_index_shape]
    exact .cons _ (.storage C S w
      (RetainedRows.mapping_under p (.ref R) kw _ rows (w.reference_root_absent C) aligned))
      (.cons x (.storage C S (.mapping keyShape keyTyped w) aligned) prior)


/-- Storage capture of `m[k]` into a local `mapping(bytes => E) storage m` or
`mapping(string => E) storage m` (the key erased to a `uint` hash, `hashKeyRows`) with a witnessed
reference value type `E`: as `capture_mapping_index_context`. Source inference of `k` is not
treated. -/
theorem capture_hashed_mapping_index_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (k : RawExpr) (κ : STy) (key : κ = .bytes .memory ∨ κ = .string .memory)
    {raw R canonical t τ} (w : ErasedWitness C S .storage raw (.ref R) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.ref (.mapping .uint (.ref R)))
      (hashKeyRows ++ canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc
      (((x, .alias (.mapping .uint (.ref R)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧
          locals1 = (x, .alias (.mapping .uint (.ref R)) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .mapping κ τ) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesis : ∃ sp, synth C (ECtx.toNCtx ((x, .alias (.mapping .uint (.ref R)) rows) :: locals))
      (.index (.name x) k) = .ok (.path (.ref R) sp) := by
    cases hs : synth C (ECtx.toNCtx ((x, .alias (.mapping .uint (.ref R)) rows) :: locals))
        (.index (.name x) k) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      rw [synth, synth_alias_cons] at hs
      simp only [bind, Except.bind] at hs
      split at hs
      · cases hs
      · cases hs; exact ⟨_, rfl⟩
  obtain ⟨sp, hs⟩ := synthesis
  rcases outcome.storage_shape C hs with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, mapping_index_shape]
    have value := RetainedRows.mapping_under .uint (.ref R) [("#hash", 1)] _ rows
      (w.reference_root_absent C) aligned
    refine .cons _ (.storage C S w value) (.cons x ?_ prior)
    rcases key with rfl | rfl
    · exact .storage C S (.bytesMapping w) aligned
    · exact .storage C S (.stringMapping w) aligned

/-- A member `x.f` of reference type of a storage struct head synthesizes a storage path. -/
private theorem synth_alias_field (x f s : String) (R : RefTy) (rows : List (String × Nat))
    (locals : ECtx) (field : C.fieldType s f = some (.ref R))
    {t : TExpr C (ECtx.toNCtx ((x, .alias (.struct s) rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .alias (.struct s) rows) :: locals)) (.field (.name x) f) = .ok t) :
    ∃ sp, t = .path (.ref R) sp := by
  rw [synth] at hs
  have : enumLit? C (ECtx.toNCtx ((x, .alias (.struct s) rows) :: locals)) (.name x) f = none := by
    simp [enumLit?, ECtx.toNCtx, NCtx.lookupTy, LocalTy.toLTy]
  simp only [this, synth_alias_cons, bind, Except.bind] at hs
  split at hs
  · cases hs
  · rename_i hu; simp only [pure, Except.pure] at hu; cases hu
    split at hs
    · rename_i T h; cases (field.symm.trans h); cases hs; exact ⟨_, rfl⟩
    · cases hs


/-- A struct member's rows come from the contract's `structWidths`, not from the head's rows. -/
theorem alias_field_shape (x f s : String) (rows : List (String × Nat)) (locals : ECtx) (R : RefTy)
    (field : C.fieldType s f = some (.ref R)) :
    exprShape C ((x, .alias (.struct s) rows) :: locals) (.field (.name x) f) =
      shapeUnder (Semantics.structWidths s) f := by
  simp only [Contract.fieldType] at field
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy, field]

/-- The memory counterpart of `synth_alias_field`. -/
private theorem synth_mem_field (x f s : String) (R : RefTy) (rows : List (String × Nat))
    (locals : ECtx) (field : C.fieldType s f = some (.ref R))
    {t : TExpr C (ECtx.toNCtx ((x, .mem (.struct s) rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .mem (.struct s) rows) :: locals)) (.field (.name x) f) = .ok t) :
    ∃ mp, t = .mpath (.ref R) mp := by
  rw [synth] at hs
  have : enumLit? C (ECtx.toNCtx ((x, .mem (.struct s) rows) :: locals)) (.name x) f = none := by
    simp [enumLit?, ECtx.toNCtx, NCtx.lookupTy, LocalTy.toLTy]
  cases hm : (Ty.ref (.struct s)).mapFree
  · simp only [this, synth_mem_cons_refused C x _ rows locals hm, bind, Except.bind] at hs
    split at hs
    · cases hs
    · rename_i hu; simp only [pure, Except.pure] at hu; cases hu; cases hs
  · simp only [this, synth_mem_cons C x _ rows locals hm, bind, Except.bind] at hs
    split at hs
    · cases hs
    · rename_i hu; simp only [pure, Except.pure] at hu; cases hu
      split at hs
      · rename_i T h; cases (field.symm.trans h); cases hs; exact ⟨_, rfl⟩
      · cases hs

/-- The memory counterpart of `alias_field_shape`. -/
theorem mem_field_shape (x f s : String) (rows : List (String × Nat)) (locals : ECtx) (R : RefTy)
    (field : C.fieldType s f = some (.ref R)) :
    exprShape C ((x, .mem (.struct s) rows) :: locals) (.field (.name x) f) =
      shapeUnder (Semantics.structWidths s) f := by
  simp only [Contract.fieldType] at field
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy, field]

/-- Storage capture of a member `x.f` of reference type of a local `S storage x`: the memo is
unchanged, and the run either keeps the expression or binds a fresh slot whose retained context
extends the input one. The member's witness and its agreement with the contract's `structWidths`
rows are inputs: no Source struct-member typing or field layout is derived, so `τ` is not tied
to the struct's declared member type here. -/
theorem capture_struct_member_context (S : Source.Ctx) (L : List (String × STy))
    (x f s : String) {raw R canonical t τ} (field : C.fieldType s f = some (.ref R))
    (w : ErasedWitness C S .storage raw (.ref R) canonical t τ)
    (member : RetainedRows (.ref R) canonical (shapeUnder (Semantics.structWidths s) f))
    (rows : List (String × Nat)) (locals : ECtx)
    (prior : RetainedContext ((x, .alias (.struct s) rows) :: locals) L)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.field (.name x) f) sc
      (((x, .alias (.struct s) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .field (.name x) f) ∧ locals1 = (x, .alias (.struct s) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesis : ∃ sp, synth C (ECtx.toNCtx ((x, .alias (.struct s) rows) :: locals))
      (.field (.name x) f) = .ok (.path (.ref R) sp) := by
    cases hs : synth C (ECtx.toNCtx ((x, .alias (.struct s) rows) :: locals))
        (.field (.name x) f) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      obtain ⟨sp, rfl⟩ := synth_alias_field C x f s R rows locals field hs
      exact ⟨sp, rfl⟩
  obtain ⟨sp, hs⟩ := synthesis
  rcases outcome.storage_shape C hs with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, alias_field_shape C x f s rows locals R field]
    exact .cons _ (.storage C S w member) prior

/-- The memory and calldata counterpart of `capture_struct_member_context`. -/
theorem capture_mem_struct_member_context (S : Source.Ctx) (L : List (String × STy))
    (x f s : String) (loc : Source.DataLoc) (hl : loc = .memory ∨ loc = .calldata)
    {raw R canonical t τ} (field : C.fieldType s f = some (.ref R))
    (w : ErasedWitness C S loc raw (.ref R) canonical t τ)
    (member : RetainedRows (.ref R) canonical (shapeUnder (Semantics.structWidths s) f))
    (rows : List (String × Nat)) (locals : ECtx)
    (prior : RetainedContext ((x, .mem (.struct s) rows) :: locals) L)
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.field (.name x) f) sc
      (((x, .mem (.struct s) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .field (.name x) f) ∧ locals1 = (x, .mem (.struct s) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesis : ∃ mp, synth C (ECtx.toNCtx ((x, .mem (.struct s) rows) :: locals))
      (.field (.name x) f) = .ok (.mpath (.ref R) mp) := by
    cases hs : synth C (ECtx.toNCtx ((x, .mem (.struct s) rows) :: locals))
        (.field (.name x) f) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      obtain ⟨mp, rfl⟩ := synth_mem_field C x f s R rows locals field hs
      exact ⟨mp, rfl⟩
  obtain ⟨mp, hs⟩ := synthesis
  rcases outcome.memory_shape C hs with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, mem_field_shape C x f s rows locals R field]
    exact .cons _ (.memory C S loc hl w member) prior

/-- Any in-bounds index into a storage fixed-length reference-array head synthesizes a storage
path; a literal index past the end is refused by `synth`, so the run fails. -/
private theorem synth_fixed_index (x : String) (R : RefTy) (n : Nat) (rows : List (String × Nat))
    (locals : ECtx) (k : RawExpr) {t : TExpr C (ECtx.toNCtx ((x, .alias (.fixed (.ref R) n) rows) ::
      locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .alias (.fixed (.ref R) n) rows) :: locals))
      (.index (.name x) k) = .ok t) :
    ∃ sp, t = .path (.ref R) sp := by
  rw [synth, synth_alias_cons] at hs
  simp only [bind, Except.bind] at hs
  repeat' split at hs
  all_goals first | cases hs | (cases hs; exact ⟨_, rfl⟩) | skip
  all_goals exact ⟨_, rfl⟩

/-- Indexing a fixed-length reference-array head at any index rebases its original rows. -/
theorem fixed_index_shape (x : String) (R : RefTy) (n : Nat) (rows : List (String × Nat))
    (locals : ECtx) (k : RawExpr) :
    exprShape C ((x, .alias (.fixed (.ref R) n) rows) :: locals) (.index (.name x) k) =
      shapeUnder rows "[]" := by
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy]

/-- The memory counterpart of `synth_fixed_index`. -/
private theorem synth_mem_fixed_index (x : String) (R : RefTy) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx) (k : RawExpr)
    {t : TExpr C (ECtx.toNCtx ((x, .mem (.fixed (.ref R) n) rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .mem (.fixed (.ref R) n) rows) :: locals))
      (.index (.name x) k) = .ok t) :
    ∃ mp, t = .mpath (.ref R) mp := by
  cases hm : (Ty.ref (.fixed (.ref R) n)).mapFree
  · rw [synth, synth_mem_cons_refused C x _ rows locals hm] at hs
    cases hs
  · rw [synth, synth_mem_cons C x _ rows locals hm] at hs
    simp only [bind, Except.bind] at hs
    repeat' split at hs
    all_goals first | cases hs | (cases hs; exact ⟨_, rfl⟩) | skip
    all_goals exact ⟨_, rfl⟩

/-- The memory counterpart of `fixed_index_shape`. -/
theorem mem_fixed_index_shape (x : String) (R : RefTy) (n : Nat) (rows : List (String × Nat))
    (locals : ECtx) (k : RawExpr) :
    exprShape C ((x, .mem (.fixed (.ref R) n) rows) :: locals) (.index (.name x) k) =
      shapeUnder rows "[]" := by
  simp [exprShape, placeShape, widthPath?, Semantics.lookupBy]

/-- `capture_reference_index_context` for a fixed-length head `x : E[n] storage` at any index
`k`. A literal index at or past `n` makes the run fail, so it is not a case here; Source
inference of `k` is not treated. -/
theorem capture_fixed_index_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (k : RawExpr) (n : Nat)
    (length : Source.arrayLen (.some (.lit (.num (.dec n 0 0)))) = some (some n))
    {raw R canonical t τ} (w : ErasedWitness C S .storage raw (.ref R) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.ref R) n) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc
      (((x, .alias (.fixed (.ref R) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧
          locals1 = (x, .alias (.fixed (.ref R) n) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .array .storage τ (some n)) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesis : ∃ sp, synth C (ECtx.toNCtx ((x, .alias (.fixed (.ref R) n) rows) :: locals))
      (.index (.name x) k) = .ok (.path (.ref R) sp) := by
    cases hs : synth C (ECtx.toNCtx ((x, .alias (.fixed (.ref R) n) rows) :: locals))
        (.index (.name x) k) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      obtain ⟨sp, rfl⟩ := synth_fixed_index C x R n rows locals k hs
      exact ⟨sp, rfl⟩
  obtain ⟨sp, hs⟩ := synthesis
  rcases outcome.storage_shape C hs with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, fixed_index_shape]
    exact .cons _ (.storage C S w
      (RetainedRows.array_under (.ref R) _ rows (w.reference_root_absent C) aligned))
      (.cons x (.storage C S (.fixed n length w) aligned) prior)

/-- The memory and calldata counterpart of `capture_fixed_index_context`. -/
theorem capture_mem_fixed_index_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (k : RawExpr) (n : Nat)
    (length : Source.arrayLen (.some (.lit (.num (.dec n 0 0)))) = some (some n))
    (loc : Source.DataLoc) (hl : loc = .memory ∨ loc = .calldata)
    {raw R canonical t τ} (w : ErasedWitness C S loc raw (.ref R) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.ref R) n) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc
      (((x, .mem (.fixed (.ref R) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧ locals1 = (x, .mem (.fixed (.ref R) n) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .array loc τ (some n)) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesis : ∃ mp, synth C (ECtx.toNCtx ((x, .mem (.fixed (.ref R) n) rows) :: locals))
      (.index (.name x) k) = .ok (.mpath (.ref R) mp) := by
    cases hs : synth C (ECtx.toNCtx ((x, .mem (.fixed (.ref R) n) rows) :: locals))
        (.index (.name x) k) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      obtain ⟨mp, rfl⟩ := synth_mem_fixed_index C x R n rows locals k hs
      exact ⟨mp, rfl⟩
  obtain ⟨mp, hs⟩ := synthesis
  rcases outcome.memory_shape C hs with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, mem_fixed_index_shape]
    exact .cons _ (.memory C S loc hl w
      (RetainedRows.array_under (.ref R) _ rows (w.reference_root_absent C) aligned))
      (.cons x (.memory C S loc hl (.fixed n length w) aligned) prior)

/-- A name with no binding in the elaborator's named context has none in the local rows. -/
private theorem unbound_lookupBy (x : String) : ∀ locals : ECtx,
    locals.toNCtx.lookupTy (Var.ofName x) = none → Semantics.lookupBy x locals = none
  | [] , _ => rfl
  | (y, b) :: rest, h => by
    simp only [ECtx.toNCtx, List.map_cons, NCtx.lookupTy] at h
    split at h
    · cases h
    · rename_i ne
      have hxy : x ≠ y := fun e => ne (e ▸ rfl)
      simp only [Semantics.lookupBy, if_neg hxy]
      exact unbound_lookupBy x rest h

/-- An element of a state variable takes its rows from the contract's `widths` under `x[]`. -/
theorem state_index_shape (locals : ECtx) (x : String) (k : RawExpr)
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none) {H : RefTy} {R : RefTy}
    (root : C.rootType x = some (.ref H))
    (elem : H = .array (.ref R) ∨ (∃ n, H = .fixed (.ref R) n) ∨ ∃ p, H = .mapping p (.ref R)) :
    exprShape C locals (.index (.name x) k) = shapeUnder C.widths (x ++ "[]") := by
  have none := unbound_lookupBy x locals unbound
  rcases elem with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩ <;>
    simp [exprShape, placeShape, widthPath?, none, root]

/-- Any index into a state array, fixed-length array or mapping with a reference element type
synthesizes a storage path. -/
private theorem synth_state_index (locals : ECtx) (x : String) (k : RawExpr)
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none) {H : RefTy} {R : RefTy}
    (root : C.rootType x = some (.ref H))
    (elem : H = .array (.ref R) ∨ (∃ n, H = .fixed (.ref R) n) ∨ ∃ p, H = .mapping p (.ref R))
    {t : TExpr C locals.toNCtx.ctx} (hs : synth C locals.toNCtx (.index (.name x) k) = .ok t) :
    ∃ sp, t = .path (.ref R) sp := by
  have head : synth C locals.toNCtx (.name x) = .ok (.path (.ref H) (.loc (.root x root))) := by
    rw [synth]
    split
    all_goals try (rename_i found; rw [unbound] at found; cases found)
    split
    · rename_i T hr; cases root.symm.trans hr; rfl
    · rename_i hr; rw [root] at hr; cases hr
  rw [synth, head] at hs
  simp only [bind, Except.bind] at hs
  rcases elem with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
  all_goals split at hs
  all_goals first | cases hs | (rename_i heq; cases heq) | skip
  all_goals (repeat' split at hs)
  all_goals first | cases hs | (cases hs; exact ⟨_, rfl⟩) | skip
  all_goals exact ⟨_, rfl⟩

/-- Capture of `x[k]` for a state variable `x` (no local binding) of type `E[]`, `E[n]` or
`mapping(K => E)` with a witnessed reference type `E`: the memo is unchanged, and the run either
keeps the expression or binds a fresh slot whose retained context extends the input one. The
element's agreement with the contract's `widths` rows is an input; relating Source's state
type to `rootType` and inferring `k` are not part of this. -/
theorem capture_state_index_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (k : RawExpr) {H R : RefTy} (root : C.rootType x = some (.ref H))
    (elem : H = .array (.ref R) ∨ (∃ n, H = .fixed (.ref R) n) ∨ ∃ p, H = .mapping p (.ref R))
    {raw canonical t τ} (w : ErasedWitness C S .storage raw (.ref R) canonical t τ)
    (member : RetainedRows (.ref R) canonical (shapeUnder C.widths (x ++ "[]")))
    (locals : ECtx) (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc (locals, next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧ locals1 = locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesis : ∃ sp, synth C locals.toNCtx (.index (.name x) k) = .ok (.path (.ref R) sp) := by
    cases hs : synth C locals.toNCtx (.index (.name x) k) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      obtain ⟨sp, rfl⟩ := synth_state_index C locals x k unbound root elem hs
      exact ⟨sp, rfl⟩
  obtain ⟨sp, hs⟩ := synthesis
  rcases outcome.storage_shape C hs with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, state_index_shape C locals x k unbound root elem]
    exact .cons _ (.storage C S w member) prior

/-- A member of a state struct of reference type takes its rows from `structWidths`. -/
theorem state_field_shape (locals : ECtx) (x f s : String)
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none)
    (root : C.rootType x = some (.ref (.struct s))) {R : RefTy}
    (field : C.fieldType s f = some (.ref R)) :
    exprShape C locals (.field (.name x) f) = shapeUnder (Semantics.structWidths s) f := by
  have none := unbound_lookupBy x locals unbound
  simp only [Contract.fieldType] at field
  simp [exprShape, placeShape, widthPath?, none, root, field]

/-- A member `x.f` of reference type of a state struct synthesizes a storage path. -/
private theorem synth_state_field (locals : ECtx) (x f s : String)
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none)
    (root : C.rootType x = some (.ref (.struct s))) {R : RefTy}
    (field : C.fieldType s f = some (.ref R))
    {t : TExpr C locals.toNCtx.ctx} (hs : synth C locals.toNCtx (.field (.name x) f) = .ok t) :
    ∃ sp, t = .path (.ref R) sp := by
  have head : synth C locals.toNCtx (.name x) = .ok (.path (.ref (.struct s)) (.loc (.root x root))) := by
    rw [synth]
    split
    all_goals try (rename_i found; rw [unbound] at found; cases found)
    split
    · rename_i T hr; cases root.symm.trans hr; rfl
    · rename_i hr; rw [root] at hr; cases hr
  have enum : enumLit? C locals.toNCtx (.name x) f = none := by
    simp [enumLit?, root]
  rw [synth] at hs
  simp only [enum, head, bind, Except.bind] at hs
  split at hs
  · cases hs
  · rename_i hu; simp only [pure, Except.pure] at hu; cases hu
    split at hs
    · rename_i T h; cases (field.symm.trans h); cases hs; exact ⟨_, rfl⟩
    · cases hs

/-- Capture of a member `x.f` of reference type of a state struct `x` (no local binding): the memo
is unchanged, and the run either keeps the expression or binds a fresh slot whose retained context
extends the input one. As for `capture_struct_member_context`, the member's witness and its
`structWidths` rows are inputs; Source member and state typing are not derived. -/
theorem capture_state_member_context (S : Source.Ctx) (L : List (String × STy))
    (x f s : String) (root : C.rootType x = some (.ref (.struct s))) {raw R canonical t τ}
    (field : C.fieldType s f = some (.ref R))
    (w : ErasedWitness C S .storage raw (.ref R) canonical t τ)
    (member : RetainedRows (.ref R) canonical (shapeUnder (Semantics.structWidths s) f))
    (locals : ECtx) (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.field (.name x) f) sc (locals, next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .field (.name x) f) ∧ locals1 = locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesis : ∃ sp, synth C locals.toNCtx (.field (.name x) f) = .ok (.path (.ref R) sp) := by
    cases hs : synth C locals.toNCtx (.field (.name x) f) with
    | error err =>
      simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
        MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
        Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
        StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run
      cases run
    | ok u =>
      obtain ⟨sp, rfl⟩ := synth_state_field C locals x f s unbound root field hs
      exact ⟨sp, rfl⟩
  obtain ⟨sp, hs⟩ := synthesis
  rcases outcome.storage_shape C hs with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · refine .inr ⟨y, output, spelling, ?_⟩
    rw [bindings, state_field_shape C locals x f s unbound root field]
    exact .cons _ (.storage C S w member) prior

/-- A successful capture of an index or member head whose synthesis is a reference path emits
a declaration: only names are kept. -/
theorem reference_capture_emits (e : RawExpr)
    (head : (∃ a k, e = .index a k) ∨ ∃ a f, e = .field a f)
    {sc locals next memo out locals' next' memo'}
    (ref : (∃ R sp, synth C locals.toNCtx e = .ok (.path (.ref R) sp)) ∨
      ∃ R mp, synth C locals.toNCtx e = .ok (.mpath (.ref R) mp))
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    out.1 ≠ [] := by
  intro kept
  obtain ⟨E, hE⟩ : ∃ E, e = E := ⟨e, rfl⟩
  rcases head with ⟨a, k, rfl⟩ | ⟨a, f, rfl⟩ <;>
    simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
      MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
      Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
      StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure] at run <;>
    rw [hE] at run ref
  all_goals
    rcases ref with ⟨R, sp, hs⟩ | ⟨R, mp, hs⟩ <;>
    simp only [hs] at run <;>
    subst hE <;>
    simp only [bind, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure, Except.bind,
      Except.pure, pure, captureRef_run, captureAs_run] at run <;>
    split at run <;>
    first
    | cases run
    | (have h := congrArg (fun q => q.1.1.1) (Except.ok.inj run)
       simp only [kept] at h
       cases h)

/-- Every successful capture of an index `a[k]` or a member `a.f` emits a declaration, so the kept
branch of the element and member theorems above never occurs: only literals and names are kept. -/
theorem element_capture_emits (e : RawExpr)
    (head : (∃ a k, e = .index a k) ∨ ∃ a f, e = .field a f)
    {sc locals next memo out locals' next' memo'}
    (run : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    out.1 ≠ [] := by
  intro kept
  cases hs : synth C locals.toNCtx e with
  | error err =>
    rcases head with ⟨a, k, rfl⟩ | ⟨a, f, rfl⟩ <;>
    simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
      MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
      Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
      StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs] at run <;>
    cases run
  | ok t =>
    rcases t with ⟨(q | R), sp⟩ | ⟨(q | R), mp⟩ | ⟨p, v⟩
    all_goals first
      | exact reference_capture_emits C e head (.inl ⟨_, _, hs⟩) run kept
      | exact reference_capture_emits C e head (.inr ⟨_, _, hs⟩) run kept
      | skip
    all_goals try (cases sp)
    all_goals try (cases mp)
    all_goals
      obtain ⟨E, hE⟩ : ∃ E, e = E := ⟨e, rfl⟩
      rcases head with ⟨a, k, rfl⟩ | ⟨a, f, rfl⟩ <;>
        simp only [captureExpr, RawExpr.isLit, synthM, nctx, ctx, bind, get, getThe,
          MonadStateOf.get, pure, liftM, monadLift, MonadLift.monadLift, Bool.false_or,
          Bool.false_eq_true, if_false, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
          StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure] at run <;>
        rw [hE] at run hs
      all_goals
        simp only [hs, TExpr.toVal?] at run
        simp only [bind, pure, ReaderT.bind, StateT.bind, StateT.get, ReaderT.pure, StateT.pure,
          Except.bind, Except.pure] at run
        cases hfn : (rawFnTyOfExpr? C locals E).orElse (fun _ => fnTyOfExpr C locals E) <;>
          cases hb : bytesOf? C locals E <;>
          cases ha : markOf? C locals "#address" E <;>
          cases he : markOf? C locals "#enum" E <;>
          simp only [hfn, hb, ha, he, List.forIn_cons, List.forIn_nil,
            bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
            Except.bind, Except.pure, captureAs_run] at run <;>
          cases hf : checkFresh C locals (toString (Var.fresh "se" next)) <;>
          simp only [hf, Except.map, declareShape_run, ECtx.setShape, beq_self_eq_true,
            ↓reduceIte] at run <;>
          (cases run <;> cases kept)

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
