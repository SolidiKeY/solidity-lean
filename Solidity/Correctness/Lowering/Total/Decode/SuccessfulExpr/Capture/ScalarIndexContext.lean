import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndex
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndexRows
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.PrimitiveLocation
/-! Actual scalar array-element and struct-member capture derives width, retained context and
unchanged Source identity; a pair `(x[k], b)` prepared with the identity callback has the same. -/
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
/-- Any index into a storage array, fixed-length array or mapping head with a primitive element
synthesizes a value of that element; a literal index past a fixed length is a synthesis error. -/
private theorem synth_alias_prim_index (x : String) (k : RawExpr) (p : PrimTy) (R : RefTy)
    (shape : R = .array (.prim p) ∨ (∃ n, R = .fixed (.prim p) n) ∨ ∃ q, R = .mapping q (.prim p))
    (rows : List (String × Nat)) (locals : ECtx)
    {t : TExpr C (ECtx.toNCtx ((x, .alias R rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .alias R rows) :: locals)) (.index (.name x) k) = .ok t) :
    ∃ v, t.toVal? = some ⟨p, v⟩ := by
  rcases shape with rfl | ⟨n, rfl⟩ | ⟨q, rfl⟩
  all_goals
    rw [synth, synth_alias_cons] at hs
    simp only [bind, Except.bind] at hs
    repeat' split at hs
  all_goals first | cases hs | (cases hs; exact ⟨_, rfl⟩) | skip
  all_goals exact ⟨_, rfl⟩

/-- The memory counterpart of `synth_alias_prim_index`, for array and fixed-length heads. -/
private theorem synth_mem_prim_index (x : String) (k : RawExpr) (p : PrimTy) (R : RefTy)
    (shape : R = .array (.prim p) ∨ ∃ n, R = .fixed (.prim p) n)
    (rows : List (String × Nat)) (locals : ECtx)
    {t : TExpr C (ECtx.toNCtx ((x, .mem R rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .mem R rows) :: locals)) (.index (.name x) k) = .ok t) :
    ∃ v, t.toVal? = some ⟨p, v⟩ := by
  rcases shape with rfl | ⟨n, rfl⟩
  all_goals
    cases hm : (Ty.ref _).mapFree
    · rw [synth, synth_mem_cons_refused C x _ rows locals hm] at hs
      cases hs
    · rw [synth, synth_mem_cons C x _ rows locals hm] at hs
      simp only [bind, Except.bind] at hs
      repeat' split at hs
      all_goals first | cases hs | (cases hs; exact ⟨_, rfl⟩) | skip
      all_goals exact ⟨_, rfl⟩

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

/-- The shared step of the scalar element contexts: for any expression `e` over a context that
synthesizes a value of `p` at width `bits` with retained rows, a successful run keeps the memo and
either keeps `e` or binds a fresh slot at the element's Source type. -/
private theorem capture_scalar_element_core (S : Source.Ctx) (L : List (String × STy))
    (e : RawExpr) (Γ : ECtx) {raw p canonical t τ} (w : ErasedWitness C S .memory raw (.prim p) canonical t τ)
    (bits : Nat)
    (value : ∀ u, synth C Γ.toNCtx e = .ok u → ∃ v, u.toVal? = some ⟨p, v⟩)
    (width : widthIn C Γ e = bits)
    (rows : RetainedRows (.prim p) canonical (("", bits) :: scalarShape C Γ e))
    (prior : RetainedContext Γ L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C e sc (Γ, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], e) ∧ locals1 = Γ) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: L)) := by
  obtain ⟨memo_eq, outcome, _⟩ := captureExpr_success C _ sc _ next memo out locals1 next1 memo1 run
  refine ⟨memo_eq, ?_⟩
  have synthesized : (out = ([], e) ∧ locals1 = Γ) ∨ ∃ u, synth C Γ.toNCtx e = .ok u := by
    cases outcome with
    | kept => exact .inl ⟨rfl, rfl⟩
    | scalar _ _ child _ => obtain ⟨u, hs, _⟩ := child; exact .inr ⟨u, hs⟩
    | storage _ _ child _ | memory _ _ child _ => exact .inr ⟨_, child⟩
  rcases synthesized with kept | ⟨u, hs⟩
  · exact .inl kept
  obtain ⟨v, hv⟩ := value u hs
  rcases outcome.scalar_shape C hs hv width with kept | ⟨y, output, spelling, bindings⟩
  · exact .inl kept
  · exact .inr ⟨y, output, spelling, bindings ▸ .cons _ (.scalar C S w rows) prior⟩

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
  have input : RetainedBinding (if memory then .mem (.array (.prim p)) rows else
      .alias (.array (.prim p)) rows) (.array loc τ none) := by
    cases memory with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢; cases hl; exact .storage C S (.array w) aligned
    | true => exact .memory C S loc hl (.array w) aligned
  exact capture_scalar_element_core C S _ _ _ (w.primitive_location .memory) _
    (fun u hs => by
      cases memory with
      | false => exact synth_alias_prim_index C x k p _ (.inl rfl) rows locals hs
      | true => exact synth_mem_prim_index C x k p _ (.inl rfl) rows locals hs)
    (scalar_index_width C memory x k p rows locals)
    (retainedRows_scalar_index_at C memory x k p rows canonical locals aligned) (.cons x input prior) run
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
  have input : RetainedBinding (if memory then .mem (.fixed (.prim p) n) rows else
      .alias (.fixed (.prim p) n) rows) (.array loc τ (some n)) := by
    cases memory with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢; cases hl
      exact .storage C S (.fixed n length w) aligned
    | true => exact .memory C S loc hl (.fixed n length w) aligned
  have rows' := retainedRows_scalar_index_at C memory x k p rows canonical locals aligned
  rw [← scalarShape_fixed_primitive_index] at rows'
  exact capture_scalar_element_core C S _ _ _ (w.primitive_location .memory) _
    (fun u hs => by
      cases memory with
      | false => exact synth_alias_prim_index C x k p _ (.inr (.inl ⟨n, rfl⟩)) rows locals hs
      | true => exact synth_mem_prim_index C x k p _ (.inr ⟨n, rfl⟩) rows locals hs)
    (fixed_scalar_index_width C memory x k p n rows locals) rows' (.cons x input prior) run
/-- A member `x.f` of primitive type of a storage struct local synthesizes a value. -/
private theorem synth_alias_scalar_member (x f s : String) {p : PrimTy}
    (rows : List (String × Nat)) (locals : ECtx) (field : C.fieldType s f = some (.prim p))
    {t : TExpr C (ECtx.toNCtx ((x, .alias (.struct s) rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .alias (.struct s) rows) :: locals)) (.field (.name x) f) = .ok t) :
    ∃ v, t.toVal? = some ⟨p, v⟩ := by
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

/-- The memory counterpart of `synth_alias_scalar_member`. -/
private theorem synth_mem_scalar_member (x f s : String) {p : PrimTy}
    (rows : List (String × Nat)) (locals : ECtx) (field : C.fieldType s f = some (.prim p))
    {t : TExpr C (ECtx.toNCtx ((x, .mem (.struct s) rows) :: locals)).ctx}
    (hs : synth C (ECtx.toNCtx ((x, .mem (.struct s) rows) :: locals)) (.field (.name x) f) = .ok t) :
    ∃ v, t.toVal? = some ⟨p, v⟩ := by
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

/-- A member read `x.f` whose name is not an internal hash spelling takes its width from its
place (`intTyOf` gives `#ripemd160`/`#ecrecover` 160 bits). -/
private theorem plain_member_width (Γ : ECtx) (x f : String) (plain : hashMember? f = none) :
    intTyOf C Γ (.field (.name x) f) =
      (pathWidth? C Γ (.field (.name x) f)).orElse fun _ => some (.uint, 256) := by
  show (if hashMember? f matches some .ripemd160 | some .ecrecover then some (.uint, 160)
    else (pathWidth? C Γ (.field (.name x) f)).orElse fun _ => some (.uint, 256)) = _
  rw [plain]; rfl

/-- The width of a primitive member `x.f` is the contract's `structWidths` row for `f`, unless
`f` spells an internal hash member (`#…`). -/
theorem struct_scalar_member_width (memory : Bool) (x f s : String) {p : PrimTy}
    (rows : List (String × Nat)) (locals : ECtx) (field : C.fieldType s f = some (.prim p))
    (plain : hashMember? f = none) :
    widthIn C ((x, if memory then .mem (.struct s) rows else .alias (.struct s) rows) :: locals)
      (.field (.name x) f) = (Semantics.lookupBy f (Semantics.structWidths s)).getD 256 := by
  simp only [Contract.fieldType] at field
  rw [widthIn, plain_member_width C _ x f plain]
  simp only [pathWidth?]
  cases memory <;> simp [widthPath?, Semantics.lookupBy, field]

/-- Capture of a member `x.f` of primitive type of a storage, memory or calldata struct local: the
memo is unchanged, and the run either keeps the expression or binds a fresh slot of the member's
Source type. `f` is not an internal hash spelling (`#…`). As in `capture_struct_member_context`, the member's witness and the agreement of the
producer's rows with it are inputs: no Source struct-member typing is derived. -/
theorem capture_struct_scalar_member_context (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x f s : String) {loc raw p canonical t τ}
    (field : C.fieldType s f = some (.prim p))
    (plain : hashMember? f = none) (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (member : RetainedRows (.prim p) canonical
      (("", (Semantics.lookupBy f (Semantics.structWidths s)).getD 256) ::
        scalarShape C ((x, if memory then .mem (.struct s) rows else .alias (.struct s) rows) ::
          locals) (.field (.name x) f)))
    (prior : RetainedContext ((x, if memory then .mem (.struct s) rows else
      .alias (.struct s) rows) :: locals) L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.field (.name x) f) sc
      (((x, if memory then .mem (.struct s) rows else .alias (.struct s) rows) :: locals), next)
        memo = .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .field (.name x) f) ∧ locals1 = (x, if memory then .mem (.struct s) rows
          else .alias (.struct s) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: L)) :=
  capture_scalar_element_core C S _ _ _ (w.primitive_location .memory) _
    (fun _ hs => by
      cases memory with
      | false => exact synth_alias_scalar_member C x f s rows locals field hs
      | true => exact synth_mem_scalar_member C x f s rows locals field hs)
    (struct_scalar_member_width C memory x f s rows locals field plain) member prior run
/-- Preparing two components with the identity callback, the first not a name, captures the
first component once and passes the second through: program, state and memo are the capture's,
and a capture failure is the preparation's. -/
theorem hoist_pair_capture_eq (a b : RawExpr) (ha : ∀ y, a ≠ .name y) (sc : ElabScope)
    (locals : ECtx) (next : Nat) (memo : CallMemo) :
    hoistArgsWith C (fun e => pure ([], e)) [a, b] sc (locals, next) memo =
    (captureExpr C a sc (locals, next) memo).map
      (fun z => (((z.1.1.1, [z.1.1.2, b]), z.1.2), z.2)) := by
  cases hc : captureExpr C a sc (locals, next) memo with
  | error err =>
    simp [hoistArgsWith, captureBefore, ctx, bind, pure, read, get, getThe,
      MonadReader.read, readThe, MonadReaderOf.read, MonadStateOf.get, ReaderT.bind, StateT.bind,
      ReaderT.read, ReaderT.pure, StateT.pure, liftM,
      monadLift, MonadLift.monadLift, Except.pure, Except.bind, Except.map, hc]
  | ok z =>
    rcases z with ⟨⟨⟨prog, e⟩, ⟨locals1, next1⟩⟩, memo1⟩
    simp [hoistArgsWith, captureBefore, ctx, bind, pure, read, get, getThe,
      MonadReader.read, readThe, MonadReaderOf.read, MonadStateOf.get, ReaderT.bind, StateT.bind,
      ReaderT.read, StateT.get, ReaderT.pure, StateT.pure, liftM,
      monadLift, MonadLift.monadLift, Except.pure, Except.bind, Except.map, hc]

/-- A successful two-component preparation, the first not a name, is a successful capture of the
first component: its program, its output in first position, the second passed through. -/
theorem hoist_pair_capture_run (a b : RawExpr) (ha : ∀ y, a ≠ .name y) {sc Γ next memo P es
    locals1 next1 memo1}
    (run : hoistArgsWith C (fun e => pure ([], e)) [a, b] sc (Γ, next) memo =
      .ok (((P, es), (locals1, next1)), memo1)) :
    ∃ out, captureExpr C a sc (Γ, next) memo = .ok ((out, (locals1, next1)), memo1) ∧
      P = out.1 ∧ es = [out.2, b] := by
  rw [hoist_pair_capture_eq C a b ha] at run
  cases hc : captureExpr C a sc (Γ, next) memo with
  | error err => simp [hc, Except.map] at run
  | ok z =>
    rcases z with ⟨⟨out, ⟨l1, n1⟩⟩, m1⟩
    simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := run
    exact ⟨out, rfl, rfl, rfl⟩

/-- The tuple component `(x[k], b)` over a primitive array head, prepared with the identity
callback: `capture_scalar_index_context` for its first component, the second passed through. -/
theorem hoist_scalar_index_pair_context (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (k b : RawExpr) (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.prim p)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo P es locals1 next1 memo1}
    (run : hoistArgsWith C (fun e => pure ([], e)) [.index (.name x) k, b] sc
      (((x, if memory then .mem (.array (.prim p)) rows else
        .alias (.array (.prim p)) rows) :: locals), next) memo =
        .ok (((P, es), (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((es = [.index (.name x) k, b] ∧ locals1 = (x, if memory then .mem (.array (.prim p)) rows
          else .alias (.array (.prim p)) rows) :: locals) ∨
        ∃ y : Var, es = [.name (toString y), b] ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .array loc τ none) :: L)) := by
  obtain ⟨out, hc, -, rfl⟩ := hoist_pair_capture_run C _ b (fun _ h => by cases h) run
  obtain ⟨memo_eq, kept | ⟨y, output, spelling, retained⟩⟩ :=
    capture_scalar_index_context C S L memory x k loc hl w rows locals aligned prior hc
  · exact ⟨memo_eq, .inl ⟨by rw [kept.1], kept.2⟩⟩
  · exact ⟨memo_eq, .inr ⟨y, by rw [output], spelling, retained⟩⟩

/-- `hoist_scalar_index_pair_context` over a fixed-length primitive head `x : E[n]`, through
`capture_fixed_scalar_index_context`. -/
theorem hoist_fixed_scalar_index_pair_context (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (k b : RawExpr) (n : Nat)
    (length : Source.arrayLen (.some (.lit (.num (.dec n 0 0)))) = some (some n))
    (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.prim p) n)
      (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo P es locals1 next1 memo1}
    (run : hoistArgsWith C (fun e => pure ([], e)) [.index (.name x) k, b] sc
      (((x, if memory then .mem (.fixed (.prim p) n) rows else
        .alias (.fixed (.prim p) n) rows) :: locals), next) memo =
        .ok (((P, es), (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((es = [.index (.name x) k, b] ∧ locals1 = (x, if memory then
          .mem (.fixed (.prim p) n) rows else .alias (.fixed (.prim p) n) rows) :: locals) ∨
        ∃ y : Var, es = [.name (toString y), b] ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .array loc τ (some n)) :: L)) := by
  obtain ⟨out, hc, -, rfl⟩ := hoist_pair_capture_run C _ b (fun _ h => by cases h) run
  obtain ⟨memo_eq, kept | ⟨y, output, spelling, retained⟩⟩ :=
    capture_fixed_scalar_index_context C S L memory x k n length loc hl w rows locals aligned
      prior hc
  · exact ⟨memo_eq, .inl ⟨by rw [kept.1], kept.2⟩⟩
  · exact ⟨memo_eq, .inr ⟨y, by rw [output], spelling, retained⟩⟩

/-- Preparing two components with the identity callback, the first a name `x`: the name is
captured (`captureBefore`) only when the second has an effect (`hasIncDec`: an increment or
decrement, an assignment or operator assignment, a named-argument call, or any other call
except an integer cast (`castTy?`: `uint8` … `uint256`, `int8` … `int256`, `uint`, `int`), a
`bytesN` cast (`bytesTy?`) or a bytes literal; so `address(..)` and other casts count), or overflow checks are on and it contains a checked narrow operation
(`hasNarrow`: `+ - * **`, or `/` and unary `-` at `int`, below 256 bits); otherwise both pass
through with state and memo unchanged. What a name capture retains is the name theorems' (a caller composes them). -/
theorem hoist_name_pair_eq (x : String) (b : RawExpr) (sc : ElabScope)
    (locals : ECtx) (next : Nat) (memo : CallMemo) :
    hoistArgsWith C (fun e => pure ([], e)) [.name x, b] sc (locals, next) memo =
    if b.hasIncDec || (sc.overflow.isSome && hasNarrow C locals b) then
      (captureExpr C (.name x) sc (locals, next) memo).map
        (fun z => (((z.1.1.1, [z.1.1.2, b]), z.1.2), z.2))
    else .ok ((([], [.name x, b]), (locals, next)), memo) := by
  by_cases h : b.hasIncDec = true ∨ sc.overflow.isSome = true ∧ hasNarrow C locals b = true
  · cases hc : captureExpr C (.name x) sc (locals, next) memo <;>
    simp [hoistArgsWith, captureBefore, ctx, bind, pure, read, get, getThe,
      MonadReader.read, readThe, MonadReaderOf.read, MonadStateOf.get, ReaderT.bind, StateT.bind,
      ReaderT.read, StateT.get, ReaderT.pure, StateT.pure, liftM,
      monadLift, MonadLift.monadLift, Except.pure, Except.bind, Except.map, hc, h]
  · simp [hoistArgsWith, captureBefore, ctx, bind, pure, read, get, getThe,
      MonadReader.read, readThe, MonadReaderOf.read, MonadStateOf.get, ReaderT.bind, StateT.bind,
      ReaderT.read, StateT.get, ReaderT.pure, StateT.pure, liftM,
      monadLift, MonadLift.monadLift, Except.pure, Except.bind, h]
/-- A name with no binding in the elaborator's named context has none in the local rows. -/
private theorem unbound_rows (x : String) : ∀ locals : ECtx,
    locals.toNCtx.lookupTy (Var.ofName x) = none → Semantics.lookupBy x locals = none
  | [] , _ => rfl
  | (y, b) :: rest, h => by
    simp only [ECtx.toNCtx, List.map_cons, NCtx.lookupTy] at h
    split at h
    · cases h
    · rename_i ne
      have hxy : x ≠ y := fun e => ne (e ▸ rfl)
      simp only [Semantics.lookupBy, if_neg hxy]
      exact unbound_rows x rest h

/-- An unbound name with a reference state type synthesizes its storage root. -/
private theorem synth_state_root (locals : ECtx) (x : String)
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none) {H : RefTy}
    (root : C.rootType x = some (.ref H)) :
    synth C locals.toNCtx (.name x) = .ok (.path (.ref H) (.loc (.root x root))) := by
  rw [synth]
  split
  all_goals try (rename_i found; rw [unbound] at found; cases found)
  split
  · rename_i T hr; cases root.symm.trans hr; rfl
  · rename_i hr; rw [root] at hr; cases hr

/-- Any index into a state array, fixed-length array or mapping with a primitive element
synthesizes a value of that element. -/
private theorem synth_state_scalar_index (locals : ECtx) (x : String) (k : RawExpr)
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none) {H : RefTy} {p : PrimTy}
    (root : C.rootType x = some (.ref H))
    (elem : H = .array (.prim p) ∨ (∃ n, H = .fixed (.prim p) n) ∨ ∃ q, H = .mapping q (.prim p))
    {t : TExpr C locals.toNCtx.ctx} (hs : synth C locals.toNCtx (.index (.name x) k) = .ok t) :
    ∃ v, t.toVal? = some ⟨p, v⟩ := by
  have head := synth_state_root C locals x unbound root
  rw [synth, head] at hs
  simp only [bind, Except.bind] at hs
  rcases elem with rfl | ⟨n, rfl⟩ | ⟨q, rfl⟩
  all_goals split at hs
  all_goals first | cases hs | (rename_i heq; cases heq) | skip
  all_goals (repeat' split at hs)
  all_goals first | cases hs | (cases hs; exact ⟨_, rfl⟩) | skip
  all_goals exact ⟨_, rfl⟩

/-- The width of a primitive element `x[k]` of a state variable is the contract's `widths` row
under `x[]`. -/
theorem state_scalar_index_width (locals : ECtx) (x : String) (k : RawExpr)
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none) {H : RefTy} {p : PrimTy}
    (root : C.rootType x = some (.ref H))
    (elem : H = .array (.prim p) ∨ (∃ n, H = .fixed (.prim p) n) ∨ ∃ q, H = .mapping q (.prim p)) :
    widthIn C locals (.index (.name x) k) =
      (Semantics.lookupBy (x ++ "[]") C.widths).getD 256 := by
  have none := unbound_rows x locals unbound
  change (((pathWidth? C locals (.index (.name x) k)).orElse
      (fun _ => some (.uint, 256))).map (·.2)).getD 256 = _
  unfold pathWidth?
  rcases elem with rfl | ⟨n, rfl⟩ | ⟨q, rfl⟩ <;> simp [widthPath?, none, root]

/-- Capture of `x[k]` for a state variable `x` (no local binding) of type `E[]`, `E[n]` or
`mapping(K => E)` with primitive `E`: the memo is unchanged, and the run either keeps the
expression or binds a fresh slot of the element's Source type, extending the retained input
context. The element's witness and the producer's rows (width from the contract's `widths`) are
inputs; relating Source's state type to `rootType` and inferring `k` are not part of this. -/
theorem capture_state_scalar_index_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (k : RawExpr) {H : RefTy} {loc raw p canonical t τ}
    (root : C.rootType x = some (.ref H))
    (elem : H = .array (.prim p) ∨ (∃ n, H = .fixed (.prim p) n) ∨ ∃ q, H = .mapping q (.prim p))
    (w : ErasedWitness C S loc raw (.prim p) canonical t τ) (locals : ECtx)
    (member : RetainedRows (.prim p) canonical
      (("", (Semantics.lookupBy (x ++ "[]") C.widths).getD 256) ::
        scalarShape C locals (.index (.name x) k)))
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc (locals, next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧ locals1 = locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: L)) :=
  capture_scalar_element_core C S _ _ _ (w.primitive_location .memory) _
    (fun _ hs => synth_state_scalar_index C locals x k unbound root elem hs)
    (state_scalar_index_width C locals x k unbound root elem) member prior run
/-- A member `x.f` of primitive type of a state struct `x` synthesizes a value. -/
private theorem synth_state_scalar_member (locals : ECtx) (x f s : String) {p : PrimTy}
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none)
    (root : C.rootType x = some (.ref (.struct s))) (field : C.fieldType s f = some (.prim p))
    {t : TExpr C locals.toNCtx.ctx} (hs : synth C locals.toNCtx (.field (.name x) f) = .ok t) :
    ∃ v, t.toVal? = some ⟨p, v⟩ := by
  have head := synth_state_root C locals x unbound root
  rw [synth] at hs
  cases he : enumLit? C locals.toNCtx (.name x) f with
  | some i =>
    simp only [enumLit?, Option.bind] at he
    split at he <;> simp_all
  | none =>
    simp only [he, head, bind, Except.bind] at hs
    split at hs
    · cases hs
    · rename_i hu; simp only [pure, Except.pure] at hu; cases hu
      split at hs
      · rename_i T h; cases (field.symm.trans h); cases hs; exact ⟨_, rfl⟩
      · cases hs

/-- The width of a primitive member `x.f` of a state struct is its `structWidths` row, unless
`f` spells an internal hash member (`#…`). -/
theorem state_scalar_member_width (locals : ECtx) (x f s : String) {p : PrimTy}
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none)
    (root : C.rootType x = some (.ref (.struct s))) (field : C.fieldType s f = some (.prim p))
    (plain : hashMember? f = none) :
    widthIn C locals (.field (.name x) f) =
      (Semantics.lookupBy f (Semantics.structWidths s)).getD 256 := by
  have none := unbound_rows x locals unbound
  simp only [Contract.fieldType] at field
  rw [widthIn, plain_member_width C _ x f plain]
  simp [pathWidth?, widthPath?, none, root, field]

/-- `capture_struct_scalar_member_context` for a member `x.f` of a state struct `x` (no local
binding): the input context is extended by the fresh slot only. The member's witness and the
producer's rows are premises; Source's state type is not related to `rootType`. -/
theorem capture_state_scalar_member_context (S : Source.Ctx) (L : List (String × STy))
    (x f s : String) {loc raw p canonical t τ} (root : C.rootType x = some (.ref (.struct s)))
    (field : C.fieldType s f = some (.prim p)) (plain : hashMember? f = none)
    (w : ErasedWitness C S loc raw (.prim p) canonical t τ) (locals : ECtx)
    (member : RetainedRows (.prim p) canonical
      (("", (Semantics.lookupBy f (Semantics.structWidths s)).getD 256) ::
        scalarShape C locals (.field (.name x) f)))
    (unbound : locals.toNCtx.lookupTy (Var.ofName x) = none)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.field (.name x) f) sc (locals, next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .field (.name x) f) ∧ locals1 = locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: L)) :=
  capture_scalar_element_core C S _ _ _ (w.primitive_location .memory) _
    (fun _ hs => synth_state_scalar_member C locals x f s unbound root field hs)
    (state_scalar_member_width C locals x f s unbound root field plain) member prior run
/-- A mapping value's width and producer markers are those of an array element of the same rows. -/
theorem mapping_scalar_index_width (x : String) (k : RawExpr) (q p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthIn C ((x, .alias (.mapping q (.prim p)) rows) :: locals) (.index (.name x) k) =
      (Semantics.lookupBy "[]" rows).getD 256 := by
  change (((pathWidth? C ((x, .alias (.mapping q (.prim p)) rows) :: locals)
      (.index (.name x) k)).orElse (fun _ => some (.uint, 256))).map (·.2)).getD 256 = _
  unfold pathWidth?
  simp [widthPath?, Semantics.lookupBy]

/-- The scalar producer's markers for `m[k]` see a mapping head as an array head. -/
theorem scalarShape_mapping_index (x : String) (k : RawExpr) (q p : PrimTy)
    (rows : List (String × Nat)) (locals : ECtx) :
    scalarShape C ((x, .alias (.mapping q (.prim p)) rows) :: locals) (.index (.name x) k) =
    scalarShape C ((x, .alias (.array (.prim p)) rows) :: locals) (.index (.name x) k) := by
  have raw (Γ : ECtx) := rawFnTyOfExpr?_other C Γ (.index (.name x) k)
    (by simp) (by simp) (by simp)
  have canon (Γ : ECtx) := fnTyOfExpr_other C Γ (.index (.name x) k)
    (by simp) (by simp) (by simp)
  simp only [scalarShape, widthPath?, Semantics.lookupBy, ↓reduceIte, bind, Option.bind, pure,
    raw, canon, extMember?, bytesOf?_index, bytesOf?_name, markOf?]

/-- Input mapping observations imply the captured value's observations, through the array
element lemma: only the value root `[]` is read, where key rows never meet it. -/
theorem retainedRows_mapping_scalar_index (x : String) (k : RawExpr) (q p : PrimTy)
    (rows kw canonical : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.ref (.mapping q (.prim p)))
      ((kw.map fun (k, n) => ("{}" ++ k, n)) ++ canonical.map fun (k,n) => ("[]" ++ k,n)) rows) :
    RetainedRows (.prim p) canonical
      (("", (Semantics.lookupBy "[]" rows).getD 256) ::
        scalarShape C ((x, .alias (.mapping q (.prim p)) rows) :: locals) (.index (.name x) k)) := by
  have at_k := scalarShape_array_index_at C false x k p rows locals
    ((Semantics.lookupBy "[]" rows).getD 256)
  have at_0 := scalarShape_array_index C false x p rows locals
    ((Semantics.lookupBy "[]" rows).getD 256)
  have obs := scalar_index_observation C false x p rows locals
  simp only [Bool.false_eq_true, ↓reduceIte] at at_k at_0 obs
  rw [scalarShape_mapping_index, at_k, ← at_0]
  intro key member
  have eq : key = "" := by simpa [metadataPositions] using member
  subst key
  rw [obs]
  have value := aligned "[]" (by simp [metadataPositions])
  rw [rowObservation_mapping_value] at value
  have rebase := rowObservation_array_rebase_eq "" canonical
  simp only [String.append_empty] at rebase
  exact rebase.symm.trans value

/-- Capture of a value `m[k]` of a local storage mapping `m : mapping(K => E)` with primitive `E`,
at any key `k`: the memo is unchanged, and the run either keeps the expression or binds a fresh
slot of the value's Source type, with the retained context extended. Source inference of `k` is
not treated. -/
theorem capture_mapping_scalar_index_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (k : RawExpr) {key q kw kt κ raw p canonical t τ}
    (keyShape : ErasedWitness C S .memory key (.prim q) kw (keyTypeSyntax kt) κ)
    (keyTyped : S.env.keyTy S.scope kt = some κ)
    (w : ErasedWitness C S .storage raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.ref (.mapping q (.prim p)))
      ((kw.map fun (k, n) => ("{}" ++ k, n)) ++ canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc
      (((x, .alias (.mapping q (.prim p)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧
          locals1 = (x, .alias (.mapping q (.prim p)) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .mapping κ τ) :: L)) :=
  capture_scalar_element_core C S _ _ _ (w.primitive_location .memory) _
    (fun _ hs => synth_alias_prim_index C x k p _ (.inr (.inr ⟨q, rfl⟩)) rows locals hs)
    (mapping_scalar_index_width C x k q p rows locals)
    (retainedRows_mapping_scalar_index C x k q p rows kw canonical locals aligned)
    (.cons x (.storage C S (.mapping keyShape keyTyped w) aligned) prior) run
/-- `capture_mapping_scalar_index_context` for a local `mapping(bytes => E) storage m` or
`mapping(string => E) storage m` (the key erased to a `uint` hash, `hashKeyRows`) with primitive
`E`. Source inference of `k` is not treated. -/
theorem capture_hashed_mapping_scalar_index_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (k : RawExpr) (κ : STy) (key : κ = .bytes .memory ∨ κ = .string .memory)
    {raw p canonical t τ} (w : ErasedWitness C S .storage raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.ref (.mapping .uint (.prim p)))
      (hashKeyRows ++ canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) k) sc
      (((x, .alias (.mapping .uint (.prim p)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
      ((out = ([], .index (.name x) k) ∧
          locals1 = (x, .alias (.mapping .uint (.prim p)) rows) :: locals) ∨
        ∃ y : Var, out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
          RetainedContext locals1 ((toString y, τ) :: (x, .mapping κ τ) :: L)) := by
  have input : RetainedBinding (.alias (.mapping .uint (.prim p)) rows) (.mapping κ τ) := by
    rcases key with rfl | rfl
    · exact .storage C S (.bytesMapping w) aligned
    · exact .storage C S (.stringMapping w) aligned
  exact capture_scalar_element_core C S _ _ _ (w.primitive_location .memory) _
    (fun _ hs => synth_alias_prim_index C x k p _ (.inr (.inr ⟨.uint, rfl⟩)) rows locals hs)
    (mapping_scalar_index_width C x k .uint p rows locals)
    (retainedRows_mapping_scalar_index C x k .uint p rows [("#hash", 1)] canonical locals aligned)
    (.cons x input prior) run
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
