import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip
import Solidity.Correctness.Lowering.Total.FunctionTypeRefs

/-!
Capture allocation and the actual Source declaration inference steps.
Child type, location, conversion and inference equations remain explicit.
These facts do not reconstruct a Source type from erased capture metadata.
In particular a successful address capture can carry duplicate markers that
the frozen localTy, localTyW, localTyA and localTyB tables refuse; see the companion examples.
The target `Solidity.Goals.lowerLoopsCorrect` remains Unstated (H3285).
-/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

open Source (Syn STy Typed)

/-- Replacing width/ABI metadata preserves the intrinsic slot type. -/
theorem withShape_toLTy (t : LocalTy) (ws : List (String × Nat)) :
    (t.withShape ws).toLTy = t.toLTy := by cases t <;> rfl

/-- Metadata on the newest capture does not add a named intrinsic slot. -/
theorem withShape_toNCtx [FreshNames] (x : String) (t : LocalTy)
    (ws : List (String × Nat)) (locals : ECtx) :
    ECtx.toNCtx ((x, t.withShape ws) :: locals) =
      ECtx.toNCtx ((x, t) :: locals) := by
  simp only [ECtx.toNCtx, List.map_cons, withShape_toLTy]

/-- The registered capture bases have canonical spellings under every
FreshNames instance; the class makes no such promise for arbitrary bases. -/
theorem fresh_roundTrip [FreshNames] (base : String)
    (hb : base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"]) (n : Nat) :
    Var.ofName (toString (Var.fresh base n)) = .fresh base n := by
  change (match FreshNames.parse (FreshNames.name base n) with
    | some (b, k) => Var.fresh b k | none => Var.user _) = _
  rw [FreshNames.roundTrip base hb n]

/-- A registered capture spelling adds the same intrinsic slot as its declaration. -/
theorem fresh_toNCtx [FreshNames] (base : String)
    (hb : base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"])
    (n : Nat) (t : LocalTy) (ws : List (String × Nat)) (locals : ECtx) :
    ECtx.toNCtx ((toString (Var.fresh base n), t.withShape ws) :: locals) =
      (Var.fresh base n, t.toLTy) :: locals.toNCtx := by
  simp only [ECtx.toNCtx, List.map_cons, fresh_roundTrip base hb, withShape_toLTy]

variable (C : Contract) [FreshNames]

/-- A successful declaration exposes its exact binding and freshness check. -/
theorem captureAs_success {base : String} {t : LocalTy} {sc : ElabScope}
    {locals locals' : ECtx} {next next' : Nat} {memo memo' : CallMemo} {x : Var}
    (h : captureAs C base t sc (locals, next) memo =
      .ok ((x, (locals', next')), memo')) :
    checkFresh C locals (toString (Var.fresh base next)) = .ok () ∧
    x = .fresh base next ∧ locals' = (toString x, t) :: locals ∧
    next' = next + 1 ∧ memo' = memo := by
  rw [captureAs_run] at h
  cases hf : checkFresh C locals (toString (Var.fresh base next)) with
  | error err => simp only [hf, Except.map] at h; cases h
  | ok u => cases u; simp only [hf, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Successful reference capture keeps the original expression's shape. -/
theorem captureRef_success {base : String} {t : LocalTy} {e : RawExpr}
    {sc : ElabScope} {locals locals' : ECtx} {next next' : Nat}
    {memo memo' : CallMemo} {x : Var}
    (h : captureRef C base t e sc (locals, next) memo =
      .ok ((x, (locals', next')), memo')) :
    locals' = (toString x, t.withShape (exprShape C locals e)) :: locals ∧
      next' = next + 1 ∧ memo' = memo := by
  rw [captureRef_run] at h
  exact (captureAs_success C h).2.2

/-- Attaching capture metadata preserves allocation, the intrinsic slot and memo. -/
theorem captureShape_success {base : String} {t : LocalTy}
    {ws : List (String × Nat)} {sc : ElabScope} {locals locals' : ECtx}
    {next next' : Nat} {memo memo' : CallMemo} {x : Var}
    (h : (do let x ← captureAs C base t
             declareShape (toString x) ws
             pure x) sc (locals, next) memo = .ok ((x, (locals', next')), memo')) :
    locals' = (toString x, t.withShape ws) :: locals ∧
    ECtx.toNCtx locals' = ECtx.toNCtx ((toString x, t) :: locals) ∧
    next' = next + 1 ∧ memo' = memo := by
  rw [capture_shape] at h
  obtain ⟨_, _, hl, hn, hm⟩ := captureAs_success C h
  exact ⟨hl, hl ▸ withShape_toNCtx _ _ _ _, hn, hm⟩

/-- The successful metadata-producing capture has exactly the named intrinsic
context of a declaration of its original slot type. -/
theorem captureShape_context {base : String}
    (hb : base ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"])
    {t : LocalTy} {ws : List (String × Nat)} {sc : ElabScope}
    {locals locals' : ECtx} {next next' : Nat} {memo memo' : CallMemo} {x : Var}
    (h : (do let x ← captureAs C base t
             declareShape (toString x) ws
             pure x) sc (locals, next) memo = .ok ((x, (locals', next')), memo')) :
    locals'.toNCtx = (Var.fresh base next, t.toLTy) :: locals.toNCtx := by
  rw [capture_shape] at h
  obtain ⟨_, hx, hl, _, _⟩ := captureAs_success C h
  rw [hl, hx]
  exact fresh_toNCtx base hb next t ws locals

omit [FreshNames] in
/-- Source infers an initialized declaration with exactly the same head binding
that identifier inference reads. All child equations and refusal guards are local. -/
theorem infer_declInit (S : Source.Ctx) (L : List (String × STy))
    (x : String) {k : Source.SCtx} {t : Syn .typeName} {l : Option Source.DataLoc}
    {e : Syn .expr} {τ σ : STy} {d : Typed (S.at L) e σ}
    (ht : t.ty S.env S.scope (l.getD .memory) = some τ)
    (hl : Source.locOK τ l true = true)
    (he : Typed.infer (S.at L) e = some ⟨σ, d⟩)
    (hi : σ.implicit S.isBase S.mapFree τ = true) :
    Source.StmtD.inferSimple S (k := k) L
      (.declVar (.varDecl t l x) (.some e)) =
        some ⟨(x, τ) :: L, .declInit ht hl d hi⟩ :=
  SuccessfulStmt.inferSimple_declInit ht hl he hi

/-- A Source declaration with a refused data location cannot create a capture slot. -/
theorem infer_declInit_location_refused (S : Source.Ctx) (L : List (String × STy))
    (x : String) {k : Source.SCtx} {t : Syn .typeName} {l : Option Source.DataLoc}
    (e : Syn .expr) {τ : STy}
    (ht : t.ty S.env S.scope (l.getD .memory) = some τ)
    (hl : Source.locOK τ l true = false) :
    Source.StmtD.inferSimple S (k := k) L
      (.declVar (.varDecl t l x) (.some e)) = none := by
  simp only [Source.StmtD.inferSimple]
  split
  · rename_i u hu
    have eq : u = τ := Option.some.inj (hu.symm.trans ht)
    subst u
    simp only [hl, Bool.false_eq_true, ↓reduceDIte]
  · rfl

/-- Successful child inference does not bypass a refused initializer conversion. -/
theorem infer_declInit_conversion_refused (S : Source.Ctx) (L : List (String × STy))
    (x : String) {k : Source.SCtx} {t : Syn .typeName} {l : Option Source.DataLoc}
    {e : Syn .expr} {τ σ : STy} {d : Typed (S.at L) e σ}
    (ht : t.ty S.env S.scope (l.getD .memory) = some τ)
    (hl : Source.locOK τ l true = true)
    (he : Typed.infer (S.at L) e = some ⟨σ, d⟩)
    (hi : σ.implicit S.isBase S.mapFree τ = false) :
    Source.StmtD.inferSimple S (k := k) L
      (.declVar (.varDecl t l x) (.some e)) = none := by
  simp only [Source.StmtD.inferSimple]
  split
  · rename_i u hu
    have eq : u = τ := Option.some.inj (hu.symm.trans ht)
    subst u
    simp only [hl, he, hi, Bool.false_eq_true, ↓reduceDIte, Option.bind_some]
  · rfl

/-- Reading the declared capture uses its new Source type, even when a name
shadows an older local or a builtin. No decoder-success premise is needed. -/
theorem infer_capture (S : Source.Ctx) (L : List (String × STy))
    (x : String) (τ : STy) (n : Nat) :
    ∃ d, Typed.inferN (n + 1) (S.at ((x, τ) :: L)) (.ident x) = some ⟨τ, d⟩ :=
  inferN_push (Γ := S.at L) x

/-- The scalar producer's metadata, including repeated kind markers. -/
def scalarShape (locals : ECtx) (e : RawExpr) : List (String × Nat) := Id.run do
  let mut ws := match widthPath? C locals e with
    | some (tb, key, .prim _) => shapeUnder tb key
    | _ => match e with
      | .name name => localShape locals name
      | _ => exprShape C locals e
  if let some ty := (rawFnTyOfExpr? C locals e).orElse (fun _ => fnTyOfExpr C locals e) then
    ws := ("#" ++ ty, 0) :: ws
  if let some n := bytesOf? C locals e then ws := ("#bytes", n) :: ws
  for marker in ["#address", "#enum"] do
    if let some n := markOf? C locals marker e then ws := (marker, n) :: ws
  return ws

/-- Exact successful producer outcomes; no metadata is normalized or discarded. -/
inductive Outcome (e : RawExpr) (locals : ECtx) (next : Nat) :
    (SProg C × RawExpr) → ECtx → Nat → Prop where
  | kept : Outcome e locals next ([], e) locals next
  | scalar (p : PrimTy) (v : Val C locals.toNCtx.ctx p)
      (child : ∃ t, synth C locals.toNCtx e = .ok t ∧ t.toVal? = some ⟨p, v⟩)
      (hf : checkFresh C locals (toString (Var.fresh "se" next)) = .ok ()) :
      Outcome e locals next
        ([.of locals.toNCtx (.declLocal p (.fresh "se" next) (some v))],
          .name (toString (Var.fresh "se" next)))
        ((toString (Var.fresh "se" next), .val p (widthIn C locals e)
          (scalarShape C locals e)) :: locals) (next + 1)
  | storage (R : RefTy) (sp : SPath C locals.toNCtx.ctx (.ref R))
      (child : synth C locals.toNCtx e = .ok (.path (.ref R) sp))
      (hf : checkFresh C locals (toString (Var.fresh "sp" next)) = .ok ()) :
      Outcome e locals next
        ([.of locals.toNCtx (.declStorage R (.fresh "sp" next) (some (.path sp)))],
          .name (toString (Var.fresh "sp" next)))
        ((toString (Var.fresh "sp" next), .alias R (exprShape C locals e)) :: locals) (next + 1)
  | memory (R : RefTy) (mp : MPath C locals.toNCtx.ctx (.ref R))
      (child : synth C locals.toNCtx e = .ok (.mpath (.ref R) mp))
      (hf : checkFresh C locals (toString (Var.fresh "mv" next)) = .ok ()) :
      Outcome e locals next
        ([.of locals.toNCtx (.declMem R (.fresh "mv" next) (some (.alias mp)) rfl mp.mapFree)],
          .name (toString (Var.fresh "mv" next)))
        ((toString (Var.fresh "mv" next), .mem R (exprShape C locals e)) :: locals) (next + 1)

/-- Observe both state layers, unlike the output-only expression observation. -/
def RunOutcome (e : RawExpr) (action : ElabM (SProg C × RawExpr)) : Prop :=
  ∀ sc locals next memo out locals' next' memo',
    action sc (locals, next) memo = .ok ((out, (locals', next')), memo') →
      memo' = memo ∧ Outcome C e locals next out locals' next'

/-- Every successful capture has one of the four exact outcomes and preserves memo. -/
private theorem captureExpr_outcome (e : RawExpr) : RunOutcome C e (captureExpr C e) := by
  unfold captureExpr
  extract_lets tail early
  have ht (u : PUnit) : RunOutcome C e (tail u) := by
    intro sc locals next memo out locals' next' memo' h
    dsimp only [tail] at h
    simp only [synthM, nctx, ctx, ElabM.lift, bind, ReaderT.bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure,
      StateT.lift, Except.bind, Except.pure, liftM, monadLift, MonadLift.monadLift] at h
    cases hs : synth C locals.toNCtx e with
    | error err => simp only [hs] at h; cases h
    | ok t =>
      simp only [hs] at h
      split at h
      · cases h; exact ⟨rfl, .kept⟩
      · cases h; exact ⟨rfl, .kept⟩
      · simp only [bind, pure, ReaderT.bind, StateT.bind, captureRef_run, captureAs_run,
          ReaderT.pure, StateT.pure, Except.bind, Except.pure] at h
        cases hf : checkFresh C locals (toString (Var.fresh "sp" next)) with
        | error err => simp only [hf, Except.map] at h; cases h
        | ok unit => cases unit; simp only [hf, Except.map] at h
                     cases h; exact ⟨rfl, .storage _ _ hs hf⟩
      · simp only [bind, pure, ReaderT.bind, StateT.bind, captureRef_run, captureAs_run,
          ReaderT.pure, StateT.pure, Except.bind, Except.pure] at h
        cases hf : checkFresh C locals (toString (Var.fresh "mv" next)) with
        | error err => simp only [hf, Except.map] at h; cases h
        | ok unit => cases unit; simp only [hf, Except.map] at h
                     cases h; exact ⟨rfl, .memory _ _ hs hf⟩
      · cases hv : t.toVal? with
        | none => simp only [hv] at h; cases h
        | some pv =>
          rcases pv with ⟨p, v⟩
          simp only [hv, bind, pure, ReaderT.bind, StateT.bind, StateT.get,
            ReaderT.pure, StateT.pure, Except.bind, Except.pure] at h
          cases hfn : (rawFnTyOfExpr? C locals e).orElse (fun _ => fnTyOfExpr C locals e) <;>
            cases hb : bytesOf? C locals e <;>
            cases ha : markOf? C locals "#address" e <;>
            cases he : markOf? C locals "#enum" e <;>
            simp only [hfn, hb, ha, he, List.forIn_cons, List.forIn_nil, pure_bind,
              bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
              Except.bind, Except.pure, captureAs_run, declareShape_run] at h
          all_goals
            cases hf : checkFresh C locals (toString (Var.fresh "se" next)) with
            | error err => simp only [hf, Except.map] at h; cases h
            | ok unit =>
              cases unit
              simp only [hf, Except.map, declareShape_run, ECtx.setShape,
                beq_self_eq_true, ↓reduceIte] at h
              cases h
              refine ⟨rfl, ?_⟩
              simpa only [scalarShape, hfn, hb, ha, he, List.forIn_cons,
                List.forIn_nil, pure_bind] using
                (Outcome.scalar (C := C) (e := e) (locals := locals) (next := next) p v ⟨t, hs, hv⟩ hf)
  have he (u : PUnit) : RunOutcome C e (early u) := by
    intro sc locals next memo out locals' next' memo' h
    dsimp only [early] at h
    simp only [pure_bind] at h
    split at h
    · rename_i name
      cases hn : Var.ofName name with
      | user userName =>
        simp only [hn] at h
        exact ht PUnit.unit sc locals next memo out locals' next' memo' h
      | fresh base i =>
        simp only [hn] at h
        change (if ((C.rootType name).isSome || sc.mutableFreshNames.contains name ||
            sc.inlined.any (fun r => decide (r.1 ≤ i) && decide (i < r.2))) then
          tail PUnit.unit else pure ([], .name name)) sc (locals, next) memo = _ at h
        split at h
        · exact ht PUnit.unit sc locals next memo out locals' next' memo' h
        · cases h; exact ⟨rfl, .kept⟩
    · exact ht PUnit.unit sc locals next memo out locals' next' memo' h
  intro sc locals next memo out locals' next' memo' h
  split at h
  · cases h; exact ⟨rfl, .kept⟩
  · split at h
    · cases h; exact ⟨rfl, .kept⟩
    · exact he PUnit.unit sc locals next memo out locals' next' memo' h

/-- The emitted declaration and metadata-bearing locals extend the same intrinsic context. -/
def ContextOutcome (e : RawExpr) (locals : ECtx) (next : Nat)
    (out : SProg C × RawExpr) (locals' : ECtx) (next' : Nat) : Prop :=
    (out = ([], e) ∧ locals' = locals ∧ next' = next) ∨
    ∃ (base : String) (t : LocalTy) (s : SStmt C),
      base ∈ ["se", "sp", "mv"] ∧
      out = ([s], .name (toString (Var.fresh base next))) ∧
      locals' = (toString (Var.fresh base next), t) :: locals ∧
      s.Γ = locals.toNCtx ∧ s.Γ' = locals'.toNCtx.ctx ∧ next' = next + 1

/-- Exact metadata outcomes imply the emitted declaration's intrinsic context. -/
theorem Outcome.context {e locals next out locals' next'}
    (h : Outcome C e locals next out locals' next') :
    ContextOutcome C e locals next out locals' next'  := by
  cases h with
  | kept => exact Or.inl ⟨rfl, rfl, rfl⟩
  | scalar p v child hf => exact Or.inr ⟨"se", _, _, by simp, rfl, rfl, rfl, rfl, rfl⟩
  | storage R sp child hf => exact Or.inr ⟨"sp", _, _, by simp, rfl, rfl, rfl, rfl, rfl⟩
  | memory R mp child hf => exact Or.inr ⟨"mv", _, _, by simp, rfl, rfl, rfl, rfl, rfl⟩

/-- Exhaustive actual-run metadata, child synthesis, canonical names and intrinsic
context correspondence. Source type interpretation is a separate obligation. -/
theorem captureExpr_success (e : RawExpr) (sc : ElabScope) (locals : ECtx)
    (next : Nat) (memo : CallMemo) (out : SProg C × RawExpr) (locals' : ECtx)
    (next' : Nat) (memo' : CallMemo)
    (h : captureExpr C e sc (locals, next) memo = .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧ Outcome C e locals next out locals' next' ∧
      ContextOutcome C e locals next out locals' next' := by
  obtain ⟨hm, ho⟩ := captureExpr_outcome C e sc locals next memo out locals' next' memo' h
  exact ⟨hm, ho, ho.context C⟩

/-- Numeric passthrough needs no synthesis or range premise: the actual producer
keeps even an oversized literal, and Source infers its exact rational type. -/
theorem capture_num_source (n : Nat) (sc : ElabScope) (locals : ECtx)
    (next : Nat) (memo : CallMemo) (S : Source.Ctx) (L : List (String × STy))
    (T : Tables) (R : CallSpellExt.Registry) :
    captureExpr C (.num n) sc (locals, next) memo =
      .ok ((([], .num n), (locals, next)), memo) ∧
    CallSpellExt.ExprX T R (.num n) (Decode.num n) ∧
    ∃ d : Typed (S.at L) (Decode.num n) (.rational (Source.Q.ofInt n)),
      Typed.infer (S.at L) (Decode.num n) = some ⟨_, d⟩ :=
by
  refine ⟨rfl, .num n, ?_⟩
  have value : (Source.NumLit.dec n 0 0).value = Source.Q.ofInt n := by
    change (⟨(n : Int) * 1, 1, by decide⟩ : Source.Q) = ⟨n, 1, by decide⟩
    simp only [Int.mul_one]
  rw [← value]
  exact ⟨.const rfl rfl rfl, rfl⟩

/-- Negative numeric passthrough also has no range premise. Source reads the
same signed rational value while the producer leaves every state layer intact. -/
theorem capture_neg_num_source (n : Nat) (sc : ElabScope) (locals : ECtx)
    (next : Nat) (memo : CallMemo) (S : Source.Ctx) (L : List (String × STy))
    (T : Tables) (R : CallSpellExt.Registry) :
    captureExpr C (.unop .neg (.num n)) sc (locals, next) memo =
      .ok ((([], .unop .neg (.num n)), (locals, next)), memo) ∧
    CallSpellExt.ExprX T R (.unop .neg (.num n)) (.unaryPrefix .neg (Decode.num n)) ∧
    ∃ d : Typed (S.at L) (.unaryPrefix .neg (Decode.num n)) (.rational (Source.Q.ofInt (-(n : Int)))),
      Typed.infer (S.at L) (.unaryPrefix .neg (Decode.num n)) = some ⟨_, d⟩ := by
  refine ⟨rfl, .neg (.num n), ?_⟩
  have value : (Source.NumLit.dec n 0 0).value.neg = Source.Q.ofInt (-(n : Int)) := by
    change (⟨-((n : Int) * 1), 1, by decide⟩ : Source.Q) = ⟨-(n : Int), 1, by decide⟩
    simp only [Int.mul_one]
  rw [← value]
  exact ⟨.const rfl rfl rfl, rfl⟩

/-- The actual producer's integer case, including primitive reads through paths.
The local child equations identify sign, width, kind metadata and Source syntax.
Other Source kinds and initial-context correspondence remain separate obligations. -/
theorem integer_outcome (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {R : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {i : Source.IntTy} {d : Typed (S.at L) a (.int i)}
    (child : CallSpellExt.ExprX T R e a ∧ Typed.infer (S.at L) a = some ⟨.int i, d⟩)
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {t : TExpr C locals.toNCtx.ctx}
    {v : Val C locals.toNCtx.ctx (if i.signed then .int else .uint)}
    (ht : synth C locals.toNCtx e = .ok t)
    (hv : t.toVal? = some ⟨(if i.signed then .int else .uint), v⟩)
    (hw : widthIn C locals e = i.bits) (hs : scalarShape C locals e = [])
    (h : Outcome C e locals next out locals' next') :
    out.1 = [] ∨ ∃ x : Var, out.2 = .name (toString x) ∧
      locals' = (toString x, .val (if i.signed then .int else .uint) i.bits) :: locals ∧
      Var.ofName (toString x) = x ∧
      ∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem (.int i.signed i.bits i.valid)) none (toString x)) (.some a)) =
        some ⟨(toString x, .int i) :: L, sd⟩ := by
  cases h with
  | kept => exact Or.inl rfl
  | scalar p w hc hf =>
    obtain ⟨u, hu, huval⟩ := hc
    have eq := Except.ok.inj (hu.symm.trans ht)
    subst u
    have eq := Option.some.inj (huval.symm.trans hv)
    cases eq
    refine Or.inr ⟨.fresh "se" next, rfl, ?_, fresh_roundTrip "se" (by simp) next, ?_⟩
    · simp only [hw, hs]
    · have hi : (STy.int i).implicit S.isBase S.mapFree (.int i) = true := by
        change i.implicit i = true
        simp [Source.IntTy.implicit]
      exact ⟨_, infer_declInit S L _ (τ := .int i) (d := d) rfl rfl child.2 hi⟩
  | storage _ _ hc _ => cases Except.ok.inj (hc.symm.trans ht); cases hv
  | memory _ _ hc _ => cases Except.ok.inj (hc.symm.trans ht); cases hv

/-- Scalar kinds whose Source spelling is elementary. Nominal and reference
kinds are separate obligations; this is not a successful-input admission test. -/
inductive ScalarKind where
  | boolean
  | integer (i : Source.IntTy)
  | address (payable : Bool)
  | bytes (n : Nat) (valid : 1 ≤ n ∧ n ≤ 32)

def ScalarKind.prim : ScalarKind → PrimTy
  | .boolean => .bool
  | .integer i => if i.signed then .int else .uint
  | .address _ | .bytes _ _ => .uint

def ScalarKind.bits : ScalarKind → Nat
  | .integer i => i.bits
  | .bytes n _ => 8 * n
  | _ => 256

def ScalarKind.elem : ScalarKind → Source.Elem
  | .boolean => .bool
  | .integer i => .int i.signed i.bits i.valid
  | .address true => .addressPayable
  | .address false => .address
  | .bytes n h => .fixedBytes n h

def ScalarKind.ty (k : ScalarKind) : STy := k.elem.ty .memory

/-- Markers are read by first match; all rows, including duplicates and other
keys, remain present. The child Source type supplies the erased payability. -/
def ScalarKind.markers : ScalarKind → List (String × Nat) → Prop
  | .boolean, ws | .integer _, ws => ws = []
  | .address _, ws => Semantics.lookupBy "#address" ws = some 20
  | .bytes n _, ws => Semantics.lookupBy "#bytes" ws = some n

/-- Address observations survive the producer's other prepended markers. -/
theorem scalarShape_address {locals : ECtx} {e : RawExpr}
    (ha : markOf? C locals "#address" e = some 20) :
    Semantics.lookupBy "#address" (scalarShape C locals e) = some 20 := by
  cases hf : (rawFnTyOfExpr? C locals e).or (fnTyOfExpr C locals e) <;>
    cases hb : bytesOf? C locals e <;> cases he : markOf? C locals "#enum" e <;>
    simp [scalarShape, hf, hb, ha, he, Semantics.lookupBy, Id.run, pure]

/-- Bytes observations survive address/enum prepending without removing rows. -/
theorem scalarShape_bytes {locals : ECtx} {e : RawExpr} {n : Nat}
    (hb : bytesOf? C locals e = some n) :
    Semantics.lookupBy "#bytes" (scalarShape C locals e) = some n := by
  cases hf : (rawFnTyOfExpr? C locals e).or (fnTyOfExpr C locals e) <;>
    cases ha : markOf? C locals "#address" e <;> cases he : markOf? C locals "#enum" e <;>
    simp [scalarShape, hf, hb, ha, he, Semantics.lookupBy, Id.run, pure]

/-- Local child metadata equations, before allocation. Width remains a separate
obligation: a bytes marker alone does not establish the producer's bit width. -/
def ScalarKind.childMarkers (k : ScalarKind) (locals : ECtx) (e : RawExpr) : Prop :=
  match k with
  | .boolean | .integer _ => scalarShape C locals e = []
  | .address _ => markOf? C locals "#address" e = some 20
  | .bytes n _ => bytesOf? C locals e = some n

/-- Child observations establish the actual captured marker rows. -/
theorem ScalarKind.markers_of_child (k : ScalarKind) {locals : ECtx} {e : RawExpr}
    (h : k.childMarkers C locals e) : k.markers (scalarShape C locals e) := by
  cases k with
  | boolean => exact h
  | integer i => exact h
  | address p => exact scalarShape_address C h
  | bytes n hn => exact scalarShape_bytes C h

/-- Concrete scalar type correspondence; no decoder success or arbitrary Source
type is an input. This relation makes no uniqueness claim about erased metadata. -/
inductive ScalarBinding : LocalTy → STy → Prop where
  | ofKind (k : ScalarKind) (ws : List (String × Nat)) (hm : k.markers ws) :
      ScalarBinding (.val k.prim k.bits ws) k.ty

/-- Pointwise named scalar contexts, including shadowed names in their order.
Contexts containing nominal/reference bindings remain a separate obligation. -/
inductive ScalarContext : ECtx → List (String × STy) → Prop where
  | nil : ScalarContext [] []
  | cons (x : String) {t : LocalTy} {τ : STy} {locals : ECtx} {L : List (String × STy)} :
      ScalarBinding t τ → ScalarContext locals L → ScalarContext ((x, t) :: locals) ((x, τ) :: L)

/-- Elementary capture declarations pass their type, location and self-conversion checks. -/
theorem ScalarKind.infer_decl (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    (x : String) {a : Syn .expr} {d : Typed (S.at L) a k.ty}
    (he : Typed.infer (S.at L) a = some ⟨k.ty, d⟩) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none x) (.some a)) = some ⟨(x, k.ty) :: L, sd⟩ := by
  have hl : Source.locOK k.ty none true = true := by
    cases k with
    | address p => cases p <;> rfl
    | _ => rfl
  have hi : k.ty.implicit S.isBase S.mapFree k.ty = true := by
    cases k with
    | integer i => change i.implicit i = true; simp [Source.IntTy.implicit]
    | address p => cases p <;> rfl
    | bytes n hn => change decide (n ≤ n) = true; simp
    | boolean => rfl
  exact ⟨_, infer_declInit S L x (τ := k.ty) (d := d) rfl hl he hi⟩

/-- A scalar initializer may have a different Source type when the actual
implicit-conversion check accepts it. The target still fixes the capture width. -/
theorem ScalarKind.infer_decl_conversion (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × STy)) (x : String) {a : Syn .expr} {σ : STy}
    {d : Typed (S.at L) a σ} (he : Typed.infer (S.at L) a = some ⟨σ, d⟩)
    (hi : σ.implicit S.isBase S.mapFree k.ty = true) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem k.elem) none x) (.some a)) =
        some ⟨(x, k.ty) :: L, sd⟩ := by
  have hl : Source.locOK k.ty none true = true := by
    cases k with
    | address p => cases p <;> rfl
    | _ => rfl
  exact ⟨_, infer_declInit S L x (τ := k.ty) (d := d) rfl hl he hi⟩

/-- Integer captures admit rational initializers exactly at the Source range
and integrality boundary; the child inference equation remains explicit. -/
theorem infer_rational_decl (S : Source.Ctx) (L : List (String × STy))
    (x : String) (i : Source.IntTy) (q : Source.Q) {a : Syn .expr}
    {d : Typed (S.at L) a (.rational q)}
    (he : Typed.infer (S.at L) a = some ⟨.rational q, d⟩) (fits : q.FitsInt i) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem (.int i.signed i.bits i.valid)) none x) (.some a)) =
        some ⟨(x, .int i) :: L, sd⟩ := by
  exact (ScalarKind.integer i).infer_decl_conversion S L x he (by
    change decide (q.FitsInt i) = true
    exact decide_eq_true fits)

/-- A successful rational child cannot bypass a failed integer range or
integrality check in the actual declaration inferencer. -/
theorem infer_rational_decl_refused (S : Source.Ctx) (L : List (String × STy))
    (x : String) (i : Source.IntTy) (q : Source.Q) {a : Syn .expr}
    {d : Typed (S.at L) a (.rational q)}
    (he : Typed.infer (S.at L) a = some ⟨.rational q, d⟩) (fits : ¬q.FitsInt i) :
    Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.elem (.int i.signed i.bits i.valid)) none x) (.some a)) = none := by
  exact infer_declInit_conversion_refused S L x rfl rfl he (by
    change decide (q.FitsInt i) = false
    exact decide_eq_false fits)

/-- Elementary scalar capture composes exact producer metadata, pointwise input
context correspondence and actual Source declaration/identifier inference.
The kept case remains explicit; nominal and reference types are not excluded
from the exhaustive producer theorem and still need their own correspondence. -/
theorem scalar_context_outcome (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {R : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {d : Typed (S.at L) a k.ty}
    (child : CallSpellExt.ExprX T R e a ∧ Typed.infer (S.at L) a = some ⟨k.ty, d⟩)
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx k.prim}
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨k.prim, v⟩)
    (hw : widthIn C locals e = k.bits) (hm : k.childMarkers C locals e)
    (hctx : ScalarContext locals L) (h : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .val k.prim k.bits (scalarShape C locals e)) :: locals ∧
      ScalarContext locals' ((toString x, k.ty) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none (toString x)) (.some a)) =
          some ⟨(toString x, k.ty) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, k.ty) :: L)) (.ident (toString x)) = some ⟨k.ty, d'⟩ := by
  cases h with
  | kept => exact Or.inl ⟨rfl, rfl⟩
  | scalar p w hc hf =>
    obtain ⟨u, hu, huval⟩ := hc
    have eq := Except.ok.inj (hu.symm.trans ht)
    subst u
    have eq := Option.some.inj (huval.symm.trans hv)
    cases eq
    rw [hw]
    refine Or.inr ⟨.fresh "se" next, rfl, fresh_roundTrip "se" (by simp) next, rfl,
      .cons _ (.ofKind k _ (k.markers_of_child C hm)) hctx, k.infer_decl S L _ child.2, ?_⟩
    exact infer_capture S L _ k.ty (Syn.ident (toString (Var.fresh "se" next))).nodes.length
  | storage _ _ hc _ => cases Except.ok.inj (hc.symm.trans ht); cases hv
  | memory _ _ hc _ => cases Except.ok.inj (hc.symm.trans ht); cases hv

/-- The enum observation is the producer's final prepended marker. -/
theorem scalarShape_enum {locals : ECtx} {e : RawExpr}
    (he : markOf? C locals "#enum" e = some 1) :
    Semantics.lookupBy "#enum" (scalarShape C locals e) = some 1 := by
  cases hf : (rawFnTyOfExpr? C locals e).or (fnTyOfExpr C locals e) <;>
    cases hb : bytesOf? C locals e <;> cases ha : markOf? C locals "#address" e <;>
    simp [scalarShape, hf, hb, ha, he, Semantics.lookupBy, Id.run, pure]

/-- Shared elementary spellings retain both sized and unsized 256-bit aliases.
This is syntax correspondence, not a decoder-success premise. -/
inductive AtomSpelling : String → Source.Elem → Prop where
  | boolean : AtomSpelling "bool" .bool
  | address : AtomSpelling "address" .address
  | payable : AtomSpelling "address" .addressPayable
  | bytes : AtomSpelling "bytes" .bytes
  | string : AtomSpelling "string" .string
  | uint : AtomSpelling "uint" (.int false 256 (by decide))
  | int : AtomSpelling "int" (.int true 256 (by decide))
  | integer (signed : Bool) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) :
      AtomSpelling ((if signed then "int" else "uint") ++ toString bits) (.int signed bits valid)
  | fixedBytes (n : Nat) (valid : 1 ≤ n ∧ n ≤ 32) :
      AtomSpelling ("bytes" ++ toString n) (.fixedBytes n valid)
  | fixedDefault (signed : Bool) :
      AtomSpelling (if signed then "fixed" else "ufixed") (.fixed signed none)
  | fixed (signed : Bool) (dims : Source.FixDims) :
      AtomSpelling ((if signed then "fixed" else "ufixed") ++ toString dims.bits ++ "x" ++
        toString dims.digits) (.fixed signed (some dims))

/-- The same written nominal path, including every qualification component. -/
def pathSpelling (path : Source.IdPath) : String :=
  String.intercalate "." (path.head :: path.tail)

mutual
/-- Shared raw/Source type syntax; semantic child equations are supplied separately.
No inference about struct layout, nominal resolution or data location is hidden here. -/
inductive TypeSpelling : RawTy → Syn .typeName → Prop where
  | atom {s e} : AtomSpelling s e → TypeSpelling (.named s) (.elem e)
  | nominal (path : Source.IdPath) :
      TypeSpelling (.named (pathSpelling path)) (.userType path)
  | array {raw t} : TypeSpelling raw t → TypeSpelling (.array raw) (.array t .none)
  | fixed {raw t} (n : Nat) : TypeSpelling raw t →
      TypeSpelling (.fixed raw n) (.array t (.some (.lit (.num (.dec n 0 0)))))
  | mapping {key raw k t} : KeySpelling key k → TypeSpelling raw t →
      TypeSpelling (.mapping key raw) (.mapping k none t none)
  | function {ps rs P R} (vis : Option Source.Visibility) (mutability : Option Source.Mutability) :
      ParamSpelling ps P → ParamSpelling rs R →
      TypeSpelling (.named (fnTyStr ps rs (vis == some .external))) (.fnType P vis mutability R)
/-- Mapping keys use the same elementary or nominal spelling. -/
inductive KeySpelling : RawTy → Source.MapKey → Prop where
  | atom {s e} (h : e ≠ .addressPayable) : AtomSpelling s e →
      KeySpelling (.named s) (.elem e h)
  | nominal (path : Source.IdPath) :
      KeySpelling (.named (pathSpelling path)) (.path path)
/-- Function components retain their original strings, order and locations;
thus `uint256` is not silently rewritten to `uint`. -/
inductive ParamSpelling : List String → Syn (.list .param) → Prop where
  | nil : ParamSpelling [] .nil
  | cons {raw t ss ts} (loc : Option Source.DataLoc) : TypeSpelling raw t → ParamSpelling ss ts →
      ParamSpelling (FunctionTypeRefs.Entry.key ⟨raw, loc⟩ :: ss) (.cons (.param t loc none) ts)
end

/-- Elementary model types and complete declaration rows, before capture.
These fixed outputs prevent primitive-name enum shadowing from changing the interpretation. -/
inductive AtomModel : Source.Elem → Ty → List (String × Nat) → Prop where
  | boolean : AtomModel .bool .bool []
  | integer (signed : Bool) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256) :
      AtomModel (.int signed bits valid) (.prim (if signed then .int else .uint))
        (if bits = 256 then [] else [("", bits)])
  | address : AtomModel .address .uint addressRows
  | payable : AtomModel .addressPayable .uint addressRows
  | fixedBytes (n : Nat) (valid : 1 ≤ n ∧ n ≤ 32) :
      AtomModel (.fixedBytes n valid) .uint
        ((if n < 32 then [("", 8 * n)] else []) ++ [("#bytes", n)])
  | bytes : AtomModel .bytes (.array .uint) dynBytesRows
  | string : AtomModel .string (.array .uint) (dynBytesRowsOf "string")

/-- The type syntax of a mapping key; the actual key-admission equation remains local. -/
def keyTypeSyntax : Source.MapKey → Syn .typeName
  | .elem e _ => .elem e
  | .path path => .userType path

/-- Common type structure with explicit producer leaf and Source child equations.
This does not assert existence for every captured shape, nor struct-field agreement. -/
inductive TypeWitness (C : Contract) (S : Source.Ctx) :
    Source.DataLoc → RawTy → Ty → List (String × Nat) → Syn .typeName → STy → Prop where
  | atom {loc s e model rows} (spelling : AtomSpelling s e) (shape : AtomModel e model rows)
      (child : elabTyW C (.named s) = .ok (model, rows)) :
      TypeWitness C S loc (.named s) model rows (.elem e) (e.ty loc)
  | enumeration {loc} (path : Source.IdPath) (decl : Source.Decl)
      (lookup : S.env.lookupPath S.scope path = [decl]) (kind : decl.kind = .enum)
      (child : elabTyW C (.named (pathSpelling path)) = .ok (.uint, enumRows)) :
      TypeWitness C S loc (.named (pathSpelling path)) .uint enumRows (.userType path)
        (.enum ⟨decl.scope, decl.name⟩)
  | structureType {loc} (path : Source.IdPath) (decl : Source.Decl) (table : Name)
      (lookup : S.env.lookupPath S.scope path = [decl]) (kind : decl.kind = .struct)
      (child : elabTyW C (.named (pathSpelling path)) = .ok (.struct table, [])) :
      TypeWitness C S loc (.named (pathSpelling path)) (.struct table) [] (.userType path)
        (.struct loc ⟨decl.scope, decl.name⟩)
  | function {loc ss ts ps rs args rets} (vis : Option Source.Visibility)
      (mutability : Option Source.Mutability) (params : ParamSpelling ss ps)
      (returns : ParamSpelling ts rs) (hp : ps.tys S.env S.scope .memory = some args)
      (hr : rs.tys S.env S.scope .memory = some rets)
      (child : elabTyW C (.named (fnTyStr ss ts (vis == some .external))) =
        .ok (.uint, [("#" ++ fnTyStr ss ts (vis == some .external), 0)])) :
      TypeWitness C S loc (.named (fnTyStr ss ts (vis == some .external))) .uint
        [("#" ++ fnTyStr ss ts (vis == some .external), 0)] (.fnType ps vis mutability rs)
        (.fn (vis == some .external) args rets mutability)
  | array {loc raw model rows t τ} : TypeWitness C S loc raw model rows t τ →
      TypeWitness C S loc (.array raw) (.array model) (rows.map fun (k, n) => ("[]" ++ k, n))
        (.array t .none) (.array loc τ none)
  | fixed {loc raw model rows t τ} (n : Nat)
      (length : Source.arrayLen (.some (.lit (.num (.dec n 0 0)))) = some (some n)) :
      TypeWitness C S loc raw model rows t τ →
      TypeWitness C S loc (.fixed raw n) (.fixed model n) (rows.map fun (k, n) => ("[]" ++ k, n))
        (.array t (.some (.lit (.num (.dec n 0 0))))) (.array loc τ (some n))
  | mapping {key raw p model kw rows k t κ τ}
      (keyShape : TypeWitness C S .memory key (.prim p) kw (keyTypeSyntax k) κ)
      (keySpelling : KeySpelling key k) (keyTyped : S.env.keyTy S.scope k = some κ) :
      TypeWitness C S .storage raw model rows t τ →
      TypeWitness C S .storage (.mapping key raw) (.mapping p model)
        (kw.map (fun (k, n) => ("{}" ++ k, n)) ++ rows.map fun (k, n) => ("[]" ++ k, n))
        (.mapping k none t none) (.mapping κ τ)
  | bytesMapping {raw model rows t τ} : TypeWitness C S .storage raw model rows t τ →
      TypeWitness C S .storage (.mapping (.named "bytes") raw) (.mapping .uint model)
        (hashKeyRows ++ rows.map fun (k, n) => ("[]" ++ k, n))
        (.mapping (.elem .bytes (by decide)) none t none) (.mapping (.bytes .memory) τ)
  | stringMapping {raw model rows t τ} : TypeWitness C S .storage raw model rows t τ →
      TypeWitness C S .storage (.mapping (.named "string") raw) (.mapping .uint model)
        (hashKeyRows ++ rows.map fun (k, n) => ("[]" ++ k, n))
        (.mapping (.elem .string (by decide)) none t none) (.mapping (.string .memory) τ)

theorem TypeWitness.spelling {S loc raw model rows t τ}
    (h : TypeWitness C S loc raw model rows t τ) : TypeSpelling raw t := by
  induction h with
  | atom spelling _ _ => exact .atom spelling
  | enumeration path _ _ _ _ => exact .nominal path
  | structureType path _ _ _ _ _ => exact .nominal path
  | function vis mutability params returns _ _ _ => exact .function vis mutability params returns
  | array _ ih => exact .array ih
  | fixed n _ _ ih => exact .fixed n ih
  | mapping _ keySpelling _ _ _ ih => exact .mapping keySpelling ih
  | bytesMapping _ ih => exact .mapping (.atom (by decide) .bytes) ih
  | stringMapping _ ih => exact .mapping (.atom (by decide) .string) ih

/-- Actual Source interpretation follows the same structure, preserving location. -/
theorem TypeWitness.source {S loc raw model rows t τ}
    (h : TypeWitness C S loc raw model rows t τ) : t.tys S.env S.scope loc = some [τ] := by
  induction h with
  | atom _ _ _ => rfl
  | enumeration path decl lookup kind _ | structureType path decl _ lookup kind _ =>
    simp [Source.Syn.tys, Source.Env.userTy, lookup, kind]
  | function _ _ _ _ hp hr _ => simp [Source.Syn.tys, hp, hr]
  | array _ ih => simp [Source.Syn.tys, Source.arrayLen, ih]
  | fixed n length _ ih => simp only [Source.Syn.tys, ih, length]
  | mapping _ _ keyTyped _ _ ih => simp [Source.Syn.tys, keyTyped, ih]
  | bytesMapping _ ih | stringMapping _ ih => simp [Source.Syn.tys, Source.Env.keyTy, Source.Elem.ty, ih]

private theorem elab_mapping_rows {key raw : RawTy} {p : PrimTy} {model : Ty} {kw rows}
    (hk : elabTyW C key = .ok (.prim p, kw)) (hv : elabTyW C raw = .ok (model, rows)) :
    elabTyW C (.mapping key raw) = .ok (.mapping p model,
      kw.map (fun (k, n) => ("{}" ++ k, n)) ++ rows.map fun (k, n) => ("[]" ++ k, n)) := by
  cases key with
  | named s =>
    have hd : dynBytesTy s = false := by
      cases hd : dynBytesTy s with
      | false => rfl
      | true =>
        simp [elabTyW, hd] at hk
        cases hk
    rw [elabTyW]
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    rw [hk, hv]
    rfl
  | mapping k v | array k | fixed k n =>
    rw [elabTyW, hk, hv] <;> first | rfl | simp

/-- Producer elaboration and every metadata row are derived, not assumed for
composite types. The dynamic-key branch retains its original precedence. -/
theorem TypeWitness.producer {S loc raw model rows t τ}
    (h : TypeWitness C S loc raw model rows t τ) : elabTyW C raw = .ok (model, rows) := by
  induction h with
  | atom _ _ child => exact child
  | enumeration _ _ _ _ child => exact child
  | structureType _ _ _ _ _ child => exact child
  | function _ _ _ _ _ _ child => exact child
  | array _ ih | fixed _ _ _ ih => rw [elabTyW, ih]; rfl
  | mapping _ _ _ _ ihk ihv => exact elab_mapping_rows C ihk ihv
  | bytesMapping _ ih | stringMapping _ ih => simp [elabTyW, dynBytesTy, ih]; rfl

/-- Pointwise binding correspondence retains every metadata row. Nominal identity
and function components use actual Source child equations; reference constructors
require a common type witness for the complete retained shape. -/
inductive Binding : LocalTy → STy → Prop where
  | scalar {t τ} : ScalarBinding t τ → Binding t τ
  | enumeration (d : Source.DeclName) (ws : List (String × Nat))
      (hm : Semantics.lookupBy "#enum" ws = some 1) :
      Binding (.val .uint 256 ws) (.enum d)
  | function (S : Source.Ctx) {ss ts P R args rets ws}
      (vis : Option Source.Visibility) (mutability : Option Source.Mutability)
      (params : ParamSpelling ss P) (returns : ParamSpelling ts R)
      (hp : P.tys S.env S.scope .memory = some args)
      (hr : R.tys S.env S.scope .memory = some rets)
      (hm : fnRow? ws "" = some (fnTyStr ss ts (vis == some .external))) :
      Binding (.val .uint 256 ws) (.fn (vis == some .external) args rets mutability)
  | storage (C : Contract) (S : Source.Ctx) {raw ref rows t τ} :
      TypeWitness C S .storage raw (.ref ref) rows t τ → Binding (.alias ref rows) τ
  | memory (C : Contract) (S : Source.Ctx) (loc : Source.DataLoc) {raw ref rows t τ}
      (location : loc = .memory ∨ loc = .calldata) :
      TypeWitness C S loc raw (.ref ref) rows t τ → Binding (.mem ref rows) τ

/-- Pointwise correspondence preserves name order and shadowing. -/
inductive Context : ECtx → List (String × STy) → Prop where
  | nil : Context [] []
  | cons (x : String) {t : LocalTy} {τ : STy} {locals : ECtx} {L : List (String × STy)} :
      Binding t τ → Context locals L → Context ((x, t) :: locals) ((x, τ) :: L)

/-- Previously established elementary contexts embed without changing bindings. -/
theorem ScalarContext.toContext {locals L} (h : ScalarContext locals L) : Context locals L := by
  induction h with
  | nil => exact .nil
  | cons x hb _ ih => exact .cons x (.scalar hb) ih

omit [FreshNames] in
/-- Enum declaration spelling resolves the same nominal identity as the child.
A marker alone neither resolves a declaration nor establishes this identity. -/
theorem infer_enum_decl (S : Source.Ctx) (L : List (String × STy)) (x : String)
    (path : Source.IdPath) (decl : Source.Decl)
    (lookup : S.env.lookupPath S.scope path = [decl]) (kind : decl.kind = .enum)
    {a : Syn .expr} {d : Typed (S.at L) a (.enum ⟨decl.scope, decl.name⟩)}
    (he : Typed.infer (S.at L) a = some ⟨.enum ⟨decl.scope, decl.name⟩, d⟩) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.userType path) none x) (.some a)) =
        some ⟨(x, .enum ⟨decl.scope, decl.name⟩) :: L, sd⟩ := by
  have ht : (Syn.userType path).ty S.env S.scope .memory =
      some (.enum ⟨decl.scope, decl.name⟩) := by
    simp [Source.Syn.ty, Source.Syn.tys, Source.Env.userTy, lookup, kind]
  have hi : (STy.enum ⟨decl.scope, decl.name⟩).implicit S.isBase S.mapFree
      (.enum ⟨decl.scope, decl.name⟩) = true := by
    change (Source.DeclName.mk decl.scope decl.name == Source.DeclName.mk decl.scope decl.name) = true
    exact beq_self_eq_true _
  exact ⟨_, infer_declInit S L x (t := .userType path) (l := none) (d := d) ht rfl he hi⟩

/-- Enum capture composes actual synthesis, child Source inference and nominal
lookup with the preserved marker rows and new Source/local context heads. -/
theorem enum_context_outcome (S : Source.Ctx) (L : List (String × STy))
    (path : Source.IdPath) (decl : Source.Decl)
    (lookup : S.env.lookupPath S.scope path = [decl]) (kind : decl.kind = .enum)
    {T : Tables} {R : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {d : Typed (S.at L) a (.enum ⟨decl.scope, decl.name⟩)}
    (child : CallSpellExt.ExprX T R e a ∧
      Typed.infer (S.at L) a = some ⟨.enum ⟨decl.scope, decl.name⟩, d⟩)
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx .uint}
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨.uint, v⟩)
    (hw : widthIn C locals e = 256) (hm : markOf? C locals "#enum" e = some 1)
    (hctx : Context locals L) (h : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .val .uint 256 (scalarShape C locals e)) :: locals ∧
      Context locals' ((toString x, .enum ⟨decl.scope, decl.name⟩) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.userType path) none (toString x)) (.some a)) =
          some ⟨(toString x, .enum ⟨decl.scope, decl.name⟩) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, .enum ⟨decl.scope, decl.name⟩) :: L))
        (.ident (toString x)) = some ⟨.enum ⟨decl.scope, decl.name⟩, d'⟩ := by
  cases h with
  | kept => exact Or.inl ⟨rfl, rfl⟩
  | scalar p w hc hf =>
    obtain ⟨u, hu, huval⟩ := hc
    have eq := Except.ok.inj (hu.symm.trans ht)
    subst u
    have eq := Option.some.inj (huval.symm.trans hv)
    cases eq
    rw [hw]
    refine Or.inr ⟨.fresh "se" next, rfl, fresh_roundTrip "se" (by simp) next, rfl,
      .cons _ (.enumeration _ _ (scalarShape_enum C hm)) hctx,
      infer_enum_decl S L _ path decl lookup kind child.2, ?_⟩
    exact infer_capture S L _ _ (Syn.ident (toString (Var.fresh "se" next))).nodes.length
  | storage _ _ hc _ => cases Except.ok.inj (hc.symm.trans ht); cases hv
  | memory _ _ hc _ => cases Except.ok.inj (hc.symm.trans ht); cases hv

/-- The common scalar allocation shape, independent of Source correspondence. -/
theorem Outcome.scalar_shape {e locals next out locals' next' p bits}
    {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx p}
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨p, v⟩)
    (hw : widthIn C locals e = bits) (h : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .val p bits (scalarShape C locals e)) :: locals := by
  cases h with
  | kept => exact Or.inl ⟨rfl, rfl⟩
  | scalar p w hc hf =>
    obtain ⟨u, hu, huval⟩ := hc
    have eq := Except.ok.inj (hu.symm.trans ht)
    subst u
    have eq := Option.some.inj (huval.symm.trans hv)
    cases eq
    rw [hw]
    exact Or.inr ⟨.fresh "se" next, rfl, fresh_roundTrip "se" (by simp) next, rfl⟩
  | storage _ _ hc _ => cases Except.ok.inj (hc.symm.trans ht); cases hv
  | memory _ _ hc _ => cases Except.ok.inj (hc.symm.trans ht); cases hv

/-- Scalar captures with converted initializers extend the same mixed context;
producer synthesis and actual Source child inference are separate local facts. -/
theorem scalar_conversion_context_outcome (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {R : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {σ : STy} {d : Typed (S.at L) a σ}
    (child : CallSpellExt.ExprX T R e a ∧ Typed.infer (S.at L) a = some ⟨σ, d⟩)
    (conversion : σ.implicit S.isBase S.mapFree k.ty = true)
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx k.prim}
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨k.prim, v⟩)
    (hw : widthIn C locals e = k.bits) (hm : k.childMarkers C locals e)
    (hctx : Context locals L) (h : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .val k.prim k.bits (scalarShape C locals e)) :: locals ∧
      Context locals' ((toString x, k.ty) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none (toString x)) (.some a)) =
          some ⟨(toString x, k.ty) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, k.ty) :: L)) (.ident (toString x)) = some ⟨k.ty, d'⟩ := by
  rcases h.scalar_shape C ht hv hw with kept | ⟨x, output, spelling, bindings⟩
  · exact Or.inl kept
  · subst locals'
    exact Or.inr ⟨x, output, spelling, rfl,
      .cons _ (.scalar (.ofKind k _ (k.markers_of_child C hm))) hctx,
      k.infer_decl_conversion S L _ child.2 conversion,
      infer_capture S L _ k.ty (Syn.ident (toString x)).nodes.length⟩

/-- A scalar head is synthesized from the nearest intrinsic binding, including
when its spelling is a canonical capture name or shadows an older binding. -/
theorem synth_scalar_cons (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx ((x, .val p bits rows) :: locals)) (.name x) =
      .ok (.val p (.simple (.local .here))) := by
  simp only [synth, ECtx.toNCtx, List.map_cons, LocalTy.toLTy, NCtx.lookupTy,
    ↓reduceIte, NCtx.idx, NCtx.find, Except.map]
  rfl

/-- Capturing a head local copies its actual width, rather than the width of
any Source type to which its initializer could also be converted. -/
theorem width_scalar_cons (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat)) (locals : ECtx) :
    widthIn C ((x, .val p bits rows) :: locals) (.name x) = bits := by
  have head : intTyOf C ((x, .val p bits rows) :: locals) (.name x) = some (p, bits) := by
    change (match Semantics.lookupBy x ((x, .val p bits rows) :: locals) with
      | some (.val p n _) => some (p, n)
      | some _ => some (.uint, 256)
      | none => match C.rootType x with
        | some (.prim p) => some (p, (Semantics.lookupBy x C.widths).getD 256)
        | _ => some (.uint, 256)) = _
    rw [Semantics.lookupBy, if_pos rfl]
  unfold widthIn
  rw [head]
  rfl

private theorem scalarShape_empty_cons (x : String) (p : PrimTy) (bits : Nat)
    (locals : ECtx) : scalarShape C ((x, .val p bits []) :: locals) (.name x) = [] := by
  simp only [scalarShape, widthPath?, localShape, rawFnTyOfExpr?_name,
    fnTyOfExpr_name, fnTyOf?, localFn?, bytesOf?_name, localBytes?, markOf?,
    localMark?, Semantics.lookupBy, beq_self_eq_true, ↓reduceIte, LocalTy.shape,
    fnRow?]
  rfl

/-- Input kind markers suffice for the actual head-local marker computation;
address and byte markers may be duplicated, and are not normalized away. -/
theorem ScalarKind.childMarkers_cons (k : ScalarKind) (x : String)
    (rows : List (String × Nat)) (locals : ECtx) (markers : k.markers rows) :
    k.childMarkers C ((x, .val k.prim k.bits rows) :: locals) (.name x) := by
  cases k with
  | boolean =>
    change rows = [] at markers
    subst rows
    exact scalarShape_empty_cons C x _ _ locals
  | integer i =>
    change rows = [] at markers
    subst rows
    exact scalarShape_empty_cons C x _ _ locals
  | address payable =>
    simpa only [ScalarKind.childMarkers, markOf?, localMark?, Semantics.lookupBy,
      beq_self_eq_true, ↓reduceIte, LocalTy.shape] using markers
  | bytes n valid =>
    simpa only [ScalarKind.childMarkers, bytesOf?_name, localBytes?, Semantics.lookupBy,
      beq_self_eq_true, ↓reduceIte, LocalTy.shape] using markers

/-- Every successful capture of a scalar head composes with actual Source
identifier inference and the actual initializer-conversion decision. Synthesis,
spelling, width and child inference are derived here. Only input binding facts
and kind observations are premises; refused conversion does not exclude a
successful producer. The full outcome retains the emitted initializer, fresh
name and counter. No scope restriction excludes passthrough or recapture. -/
theorem capture_scalar_head_conversion (k : ScalarKind) (S : Source.Ctx)
    (L : List (String × STy)) (T : Tables) (R : CallSpellExt.Registry)
    (x : String) (rows : List (String × Nat)) (locals : ECtx) (σ : STy)
    (binding : Binding (.val k.prim k.bits rows) σ) (context : Context locals L)
    (markers : k.markers rows)
    (sc : ElabScope) (next : Nat) (memo : CallMemo) (out : SProg C × RawExpr)
    (locals' : ECtx) (next' : Nat) (memo' : CallMemo)
    (run : captureExpr C (.name x) sc (((x, .val k.prim k.bits rows) :: locals), next) memo =
      .ok ((out, (locals', next')), memo')) :
    memo' = memo ∧
    Outcome C (.name x) ((x, .val k.prim k.bits rows) :: locals) next out locals' next' ∧
    ContextOutcome C (.name x) ((x, .val k.prim k.bits rows) :: locals) next out locals' next' ∧
    ((out = ([], .name x) ∧ locals' = (x, .val k.prim k.bits rows) :: locals ∧
      ∃ d, Typed.infer (S.at ((x, σ) :: L)) (.ident x) = some ⟨σ, d⟩) ∨
    ∃ y : Var,
      out.2 = .name (toString y) ∧ Var.ofName (toString y) = y ∧
      locals' = (toString y, .val k.prim k.bits
        (scalarShape C ((x, .val k.prim k.bits rows) :: locals) (.name x))) ::
          (x, .val k.prim k.bits rows) :: locals ∧
      Context locals' ((toString y, k.ty) :: (x, σ) :: L) ∧
      ((σ.implicit S.isBase S.mapFree k.ty = true ∧
        ∃ sd, Source.StmtD.inferSimple S (k := .body) ((x, σ) :: L)
          (.declVar (.varDecl (.elem k.elem) none (toString y)) (.some (.ident x))) =
            some ⟨(toString y, k.ty) :: (x, σ) :: L, sd⟩) ∨
       (σ.implicit S.isBase S.mapFree k.ty = false ∧
        Source.StmtD.inferSimple S (k := .body) ((x, σ) :: L)
          (.declVar (.varDecl (.elem k.elem) none (toString y)) (.some (.ident x))) = none)) ∧
      ∃ d, Typed.infer (S.at ((toString y, k.ty) :: (x, σ) :: L)) (.ident (toString y)) =
        some ⟨k.ty, d⟩) := by
  obtain ⟨d, child⟩ := infer_capture S L x σ (Syn.ident x).nodes.length
  obtain ⟨hm, outcome, shape⟩ := captureExpr_success C (.name x) sc
    ((x, .val k.prim k.bits rows) :: locals) next memo out locals' next' memo' run
  have synthesis := synth_scalar_cons C x k.prim k.bits rows locals
  have width := width_scalar_cons C x k.prim k.bits rows locals
  have marks := k.childMarkers_cons C x rows locals markers
  refine ⟨hm, outcome, shape, ?_⟩
  cases conversion : σ.implicit S.isBase S.mapFree k.ty with
  | true =>
    have result := scalar_conversion_context_outcome C k S ((x, σ) :: L)
      (T := T) (R := R) ⟨.name x, child⟩ conversion synthesis rfl width marks
      (.cons x binding context) outcome
    rcases result with ⟨kept, same⟩ | ⟨y, output, spelling, bindings, ctx, decl, ident⟩
    · exact Or.inl ⟨kept, same, d, child⟩
    · exact Or.inr ⟨y, output, spelling, bindings, ctx, Or.inl ⟨rfl, decl⟩, ident⟩
  | false =>
    rcases outcome.scalar_shape C synthesis rfl width with ⟨kept, same⟩ |
      ⟨y, output, spelling, bindings⟩
    · exact Or.inl ⟨kept, same, d, child⟩
    · subst locals'
      have location : Source.locOK k.ty none true = true := by
        cases k with
        | address payable => cases payable <;> rfl
        | _ => rfl
      exact Or.inr ⟨y, output, spelling, rfl,
        .cons _ (.scalar (.ofKind k _ (k.markers_of_child C marks))) (.cons x binding context),
        Or.inr ⟨rfl, infer_declInit_conversion_refused S ((x, σ) :: L) (toString y)
          rfl location child conversion⟩,
        infer_capture S ((x, σ) :: L) (toString y) k.ty (Syn.ident (toString y)).nodes.length⟩

/-- Elementary scalar capture also composes with the broader pointwise context,
including existing nominal bindings. The original scalar-only theorem is retained. -/
theorem scalar_mixed_context_outcome (k : ScalarKind) (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {R : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {d : Typed (S.at L) a k.ty}
    (child : CallSpellExt.ExprX T R e a ∧ Typed.infer (S.at L) a = some ⟨k.ty, d⟩)
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx k.prim}
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨k.prim, v⟩)
    (hw : widthIn C locals e = k.bits) (hm : k.childMarkers C locals e)
    (hctx : Context locals L) (h : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .val k.prim k.bits (scalarShape C locals e)) :: locals ∧
      Context locals' ((toString x, k.ty) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.elem k.elem) none (toString x)) (.some a)) =
          some ⟨(toString x, k.ty) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, k.ty) :: L)) (.ident (toString x)) = some ⟨k.ty, d'⟩ := by
  have conversion : k.ty.implicit S.isBase S.mapFree k.ty = true := by
    cases k with
    | integer i => change i.implicit i = true; simp [Source.IntTy.implicit]
    | address p => cases p <;> rfl
    | bytes n hn => change decide (n ≤ n) = true; simp
    | boolean => rfl
  exact scalar_conversion_context_outcome C k S L child conversion ht hv hw hm hctx h

/-- The selected function signature survives the other prepended markers.
The original metadata tail, including duplicate signatures, is retained. -/
theorem scalarShape_function {locals : ECtx} {e : RawExpr} {sig : String}
    (hs : (rawFnTyOfExpr? C locals e).orElse (fun _ => fnTyOfExpr C locals e) = some sig)
    (hf : fnTy? sig = true) :
    fnRow? (scalarShape C locals e) "" = some sig := by
  have mark (rows : List (String × Nat)) :
      fnRow? (("#" ++ sig, 0) :: rows) "" = some sig := by
    simpa using FunctionTypeRoundTrip.fnRow?_marker "" hf 0 rows
  have bytes (n : Nat) (rows : List (String × Nat)) :
      fnRow? (("#bytes", n) :: rows) "" = fnRow? rows "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rows rfl
  have address (n : Nat) (rows : List (String × Nat)) :
      fnRow? (("#address", n) :: rows) "" = fnRow? rows "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rows rfl
  have enumeration (n : Nat) (rows : List (String × Nat)) :
      fnRow? (("#enum", n) :: rows) "" = fnRow? rows "" :=
    FunctionTypeRoundTrip.fnRow?_skip "" n rows rfl
  have hs' : (rawFnTyOfExpr? C locals e).or (fnTyOfExpr C locals e) = some sig := by
    simpa using hs
  cases hb : bytesOf? C locals e <;> cases ha : markOf? C locals "#address" e <;>
    cases he : markOf? C locals "#enum" e <;>
    simp [scalarShape, hs', hb, ha, he, Id.run, pure, Bind.bind, bytes, address, enumeration, mark]

omit [FreshNames] in
/-- Actual function declaration inference from the parameter/return child equations.
The signature marker does not determine the erased mutability. -/
theorem infer_function_decl (S : Source.Ctx) (L : List (String × STy)) (x : String)
    (ps rs : Syn (.list .param)) (vis : Option Source.Visibility)
    (mutability : Option Source.Mutability) (args rets : List STy)
    (hp : ps.tys S.env S.scope .memory = some args)
    (hr : rs.tys S.env S.scope .memory = some rets)
    {a : Syn .expr} {d : Typed (S.at L) a (.fn (vis == some .external) args rets mutability)}
    (he : Typed.infer (S.at L) a = some ⟨.fn (vis == some .external) args rets mutability, d⟩) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl (.fnType ps vis mutability rs) none x) (.some a)) =
        some ⟨(x, .fn (vis == some .external) args rets mutability) :: L, sd⟩ := by
  have ht : (Syn.fnType ps vis mutability rs).ty S.env S.scope .memory =
      some (.fn (vis == some .external) args rets mutability) := by
    simp [Source.Syn.ty, Source.Syn.tys, hp, hr]
  have hi : (STy.fn (vis == some .external) args rets mutability).implicit S.isBase S.mapFree
      (.fn (vis == some .external) args rets mutability) = true := by
    change (((vis == some .external) == (vis == some .external)) &&
      STy.sameList args args && STy.sameList rets rets && (mutability == mutability)) = true
    rw [STy.sameList_refl, STy.sameList_refl]
    simp only [beq_self_eq_true, Bool.true_and]
  exact ⟨_, infer_declInit S L x (t := .fnType ps vis mutability rs) (l := none) (d := d)
    ht rfl he hi⟩

/-- Function captures preserve the complete rows and extend a mixed context.
Original component strings are linked to Source syntax, not normalized through a decoder. -/
theorem function_context_outcome (S : Source.Ctx) (L : List (String × STy))
    (ss ts : List String) (ps rs : Syn (.list .param))
    (vis : Option Source.Visibility) (mutability : Option Source.Mutability)
    (args rets : List STy) (params : ParamSpelling ss ps) (returns : ParamSpelling ts rs)
    (hp : ps.tys S.env S.scope .memory = some args)
    (hr : rs.tys S.env S.scope .memory = some rets)
    {T : Tables} {R : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {d : Typed (S.at L) a (.fn (vis == some .external) args rets mutability)}
    (child : CallSpellExt.ExprX T R e a ∧
      Typed.infer (S.at L) a = some ⟨.fn (vis == some .external) args rets mutability, d⟩)
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx .uint}
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨.uint, v⟩)
    (hw : widthIn C locals e = 256)
    (hs : (rawFnTyOfExpr? C locals e).orElse (fun _ => fnTyOfExpr C locals e) =
      some (fnTyStr ss ts (vis == some .external)))
    (hctx : Context locals L) (h : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .val .uint 256 (scalarShape C locals e)) :: locals ∧
      Context locals' ((toString x, .fn (vis == some .external) args rets mutability) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl (.fnType ps vis mutability rs) none (toString x)) (.some a)) =
          some ⟨(toString x, .fn (vis == some .external) args rets mutability) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, .fn (vis == some .external) args rets mutability) :: L))
        (.ident (toString x)) = some ⟨.fn (vis == some .external) args rets mutability, d'⟩ := by
  cases h with
  | kept => exact Or.inl ⟨rfl, rfl⟩
  | scalar p w hc hf =>
    obtain ⟨u, hu, huval⟩ := hc
    have eq := Except.ok.inj (hu.symm.trans ht)
    subst u
    have eq := Option.some.inj (huval.symm.trans hv)
    cases eq
    rw [hw]
    refine Or.inr ⟨.fresh "se" next, rfl, fresh_roundTrip "se" (by simp) next, rfl,
      .cons _ (.function S vis mutability params returns hp hr
        (scalarShape_function C hs (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ _))) hctx,
      infer_function_decl S L _ ps rs vis mutability args rets hp hr child.2, ?_⟩
    exact infer_capture S L _ _ (Syn.ident (toString (Var.fresh "se" next))).nodes.length
  | storage _ _ hc _ => cases Except.ok.inj (hc.symm.trans ht); cases hv
  | memory _ _ hc _ => cases Except.ok.inj (hc.symm.trans ht); cases hv

/-- The common storage allocation shape before Source context extension. -/
theorem Outcome.storage_shape {e locals next out locals' next' ref}
    {path : SPath C locals.toNCtx.ctx (.ref ref)}
    (synthesis : synth C locals.toNCtx e = .ok (.path (.ref ref) path))
    (outcome : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .alias ref (exprShape C locals e)) :: locals := by
  cases outcome with
  | kept => exact Or.inl ⟨rfl, rfl⟩
  | scalar p v hc _ =>
    obtain ⟨u, hu, hv⟩ := hc
    have eq := Except.ok.inj (hu.symm.trans synthesis)
    subst u
    cases hv
  | storage r path hc _ =>
    have eq := Except.ok.inj (hc.symm.trans synthesis)
    cases eq
    exact Or.inr ⟨.fresh "sp" next, rfl, fresh_roundTrip "sp" (by simp) next, rfl⟩
  | memory _ _ hc _ => cases Except.ok.inj (hc.symm.trans synthesis)

/-- The common memory allocation shape before Source context extension. -/
theorem Outcome.memory_shape {e locals next out locals' next' ref}
    {path : MPath C locals.toNCtx.ctx (.ref ref)}
    (synthesis : synth C locals.toNCtx e = .ok (.mpath (.ref ref) path))
    (outcome : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .mem ref (exprShape C locals e)) :: locals := by
  cases outcome with
  | kept => exact Or.inl ⟨rfl, rfl⟩
  | scalar p v hc _ =>
    obtain ⟨u, hu, hv⟩ := hc
    have eq := Except.ok.inj (hu.symm.trans synthesis)
    subst u
    cases hv
  | memory r path hc _ =>
    have eq := Except.ok.inj (hc.symm.trans synthesis)
    cases eq
    exact Or.inr ⟨.fresh "mv" next, rfl, fresh_roundTrip "mv" (by simp) next, rfl⟩
  | storage _ _ hc _ => cases Except.ok.inj (hc.symm.trans synthesis)

/-- A storage capture derives its Source declaration and context extension from
actual child equations. The witness describes the complete input shape. -/
theorem storage_context_outcome (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {registry : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {ref : RefTy} {sp : SPath C locals.toNCtx.ctx (.ref ref)} {raw : RawTy}
    {t : Syn .typeName} {τ σ : STy} {d : Typed (S.at L) a σ}
    (witness : TypeWitness C S .storage raw (.ref ref) (exprShape C locals e) t τ)
    (child : CallSpellExt.ExprX T registry e a ∧ Typed.infer (S.at L) a = some ⟨σ, d⟩)
    (synthesis : synth C locals.toNCtx e = .ok (.path (.ref ref) sp))
    (location : Source.locOK τ (some .storage) true = true)
    (conversion : σ.implicit S.isBase S.mapFree τ = true)
    (context : Context locals L) (outcome : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .alias ref (exprShape C locals e)) :: locals ∧
      Context locals' ((toString x, τ) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl t (some .storage) (toString x)) (.some a)) =
          some ⟨(toString x, τ) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, τ) :: L)) (.ident (toString x)) = some ⟨τ, d'⟩ := by
  have ht : t.ty S.env S.scope .storage = some τ := by
    simp only [Source.Syn.ty, witness.source C]
  rcases outcome.storage_shape C synthesis with kept | ⟨x, output, spelling, bindings⟩
  · exact Or.inl kept
  · subst locals'
    exact Or.inr ⟨x, output, spelling, rfl, .cons _ (.storage C S witness) context,
      ⟨_, infer_declInit S L _ (t := t) (l := some .storage) ht location child.2 conversion⟩,
      infer_capture S L _ τ (Syn.ident (toString x)).nodes.length⟩

/-- Memory captures use the explicitly selected Source target location, subject
to actual location and conversion guards. The intrinsic `.mem` tag alone does
not choose between memory and calldata, or imply equality with the child location. -/
theorem memory_context_outcome (S : Source.Ctx) (L : List (String × STy))
    (loc : Source.DataLoc) (admitted : loc = .memory ∨ loc = .calldata)
    {T : Tables} {registry : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {ref : RefTy} {mp : MPath C locals.toNCtx.ctx (.ref ref)} {raw : RawTy}
    {t : Syn .typeName} {τ σ : STy} {d : Typed (S.at L) a σ}
    (witness : TypeWitness C S loc raw (.ref ref) (exprShape C locals e) t τ)
    (child : CallSpellExt.ExprX T registry e a ∧ Typed.infer (S.at L) a = some ⟨σ, d⟩)
    (synthesis : synth C locals.toNCtx e = .ok (.mpath (.ref ref) mp))
    (location : Source.locOK τ (some loc) true = true)
    (conversion : σ.implicit S.isBase S.mapFree τ = true)
    (context : Context locals L) (outcome : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .mem ref (exprShape C locals e)) :: locals ∧
      Context locals' ((toString x, τ) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl t (some loc) (toString x)) (.some a)) =
          some ⟨(toString x, τ) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, τ) :: L)) (.ident (toString x)) = some ⟨τ, d'⟩ := by
  have ht : t.ty S.env S.scope loc = some τ := by
    simp only [Source.Syn.ty, witness.source C]
  rcases outcome.memory_shape C synthesis with kept | ⟨x, output, spelling, bindings⟩
  · exact Or.inl kept
  · subst locals'
    exact Or.inr ⟨x, output, spelling, rfl, .cons _ (.memory C S loc admitted witness) context,
      ⟨_, infer_declInit S L _ (t := t) (l := some loc) ht location child.2 conversion⟩,
      infer_capture S L _ τ (Syn.ident (toString x)).nodes.length⟩

mutual
/-- Component spelling after erasure carries actual nominal resolution and
producer leaf equations; syntax alone cannot choose a UDVT underlying type. -/
inductive ErasedSpelling (C : Contract) (S : Source.Ctx) : RawTy → Syn .typeName → Prop where
  | existing {loc r m ws t τ} : TypeWitness C S loc r m ws t τ → ErasedSpelling C S r t
  | contract (path : Source.IdPath) (decl : Source.Decl)
      (lookup : S.env.lookupPath S.scope path = [decl])
      (kind : decl.kind = .contract ∨ decl.kind = .interface)
      (child : elabTyW C (.named "address") = .ok (.uint, addressRows)) :
      ErasedSpelling C S (.named "address") (.userType path)
  | underlying {s el m ws} (path : Source.IdPath) (name : String)
      (scope : Option String) (top : Bool)
      (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩])
      (spelling : AtomSpelling s el) (shape : AtomModel el m ws)
      (child : elabTyW C (.named s) = .ok (m, ws)) :
      ErasedSpelling C S (.named s) (.userType path)
  | array {r t} : ErasedSpelling C S r t → ErasedSpelling C S (.array r) (.array t .none)
  | fixed {r t} (n : Nat) : ErasedSpelling C S r t →
      ErasedSpelling C S (.fixed r n) (.array t (.some (.lit (.num (.dec n 0 0)))))
  | mapping {key raw k t} : ErasedSpelling C S key (keyTypeSyntax k) → ErasedSpelling C S raw t →
      ErasedSpelling C S (.mapping key raw) (.mapping k none t none)
  | function {ss ts ps rs} (vis : Option Source.Visibility) (mutability : Option Source.Mutability) :
      ErasedParams C S ss ps → ErasedParams C S ts rs →
      ErasedSpelling C S (.named (fnTyStr ss ts (vis == some .external))) (.fnType ps vis mutability rs)
/-- Function components retain their order, locations and underlying spellings. -/
inductive ErasedParams (C : Contract) (S : Source.Ctx) : List String → Syn (.list .param) → Prop where
  | nil : ErasedParams C S [] .nil
  | cons {r t ss ps} (loc : Option Source.DataLoc) : ErasedSpelling C S r t → ErasedParams C S ss ps →
      ErasedParams C S (FunctionTypeRefs.Entry.key ⟨r, loc⟩ :: ss) (.cons (.param t loc none) ps)
end

/-- Type interpretation after nominal erasure. Canonical producer rows are
still exact; this does not reconstruct nominal identity from those rows. -/
inductive ErasedWitness (C : Contract) (S : Source.Ctx) :
    Source.DataLoc → RawTy → Ty → List (String × Nat) → Syn .typeName → STy → Prop where
  | existing {loc r m ws t τ} : TypeWitness C S loc r m ws t τ →
      ErasedWitness C S loc r m ws t τ
  | contract {loc} (path : Source.IdPath) (decl : Source.Decl)
      (lookup : S.env.lookupPath S.scope path = [decl])
      (kind : decl.kind = .contract ∨ decl.kind = .interface)
      (child : elabTyW C (.named "address") = .ok (.uint, addressRows)) :
      ErasedWitness C S loc (.named "address") .uint addressRows (.userType path)
        (.contract ⟨decl.scope, decl.name⟩)
  | udvt {loc s el m ws} (path : Source.IdPath) (name : String)
      (scope : Option String) (top : Bool)
      (lookup : S.env.lookupPath S.scope path = [⟨.udvt, name, scope, top, .udvt name el⟩])
      (spelling : AtomSpelling s el) (shape : AtomModel el m ws)
      (child : elabTyW C (.named s) = .ok (m, ws)) :
      ErasedWitness C S loc (.named s) m ws (.userType path) (.udvt ⟨scope, name⟩)
  | array {loc r m ws t τ} : ErasedWitness C S loc r m ws t τ →
      ErasedWitness C S loc (.array r) (.array m) (ws.map fun (k, n) => ("[]" ++ k, n))
        (.array t .none) (.array loc τ none)
  | fixed {loc r m ws t τ} (n : Nat)
      (length : Source.arrayLen (.some (.lit (.num (.dec n 0 0)))) = some (some n)) :
      ErasedWitness C S loc r m ws t τ →
      ErasedWitness C S loc (.fixed r n) (.fixed m n)
        (ws.map fun (k, n) => ("[]" ++ k, n))
        (.array t (.some (.lit (.num (.dec n 0 0))))) (.array loc τ (some n))
  | mapping {key raw p m kw ws k t κ τ}
      (keyShape : ErasedWitness C S .memory key (.prim p) kw (keyTypeSyntax k) κ)
      (keyTyped : S.env.keyTy S.scope k = some κ) :
      ErasedWitness C S .storage raw m ws t τ →
      ErasedWitness C S .storage (.mapping key raw) (.mapping p m)
        (kw.map (fun (k, n) => ("{}" ++ k, n)) ++ ws.map fun (k, n) => ("[]" ++ k, n))
        (.mapping k none t none) (.mapping κ τ)
  | bytesMapping {raw m ws t τ} : ErasedWitness C S .storage raw m ws t τ →
      ErasedWitness C S .storage (.mapping (.named "bytes") raw) (.mapping .uint m)
        (hashKeyRows ++ ws.map fun (k, n) => ("[]" ++ k, n))
        (.mapping (.elem .bytes (by decide)) none t none) (.mapping (.bytes .memory) τ)
  | stringMapping {raw m ws t τ} : ErasedWitness C S .storage raw m ws t τ →
      ErasedWitness C S .storage (.mapping (.named "string") raw) (.mapping .uint m)
        (hashKeyRows ++ ws.map fun (k, n) => ("[]" ++ k, n))
        (.mapping (.elem .string (by decide)) none t none) (.mapping (.string .memory) τ)
  | function {loc ss ts ps rs args rets} (vis : Option Source.Visibility)
      (mutability : Option Source.Mutability) (params : ErasedParams C S ss ps)
      (returns : ErasedParams C S ts rs) (hp : ps.tys S.env S.scope .memory = some args)
      (hr : rs.tys S.env S.scope .memory = some rets)
      (child : elabTyW C (.named (fnTyStr ss ts (vis == some .external))) =
        .ok (.uint, [("#" ++ fnTyStr ss ts (vis == some .external), 0)])) :
      ErasedWitness C S loc (.named (fnTyStr ss ts (vis == some .external))) .uint
        [("#" ++ fnTyStr ss ts (vis == some .external), 0)] (.fnType ps vis mutability rs)
        (.fn (vis == some .external) args rets mutability)

/-- Every semantic erasure witness retains the corresponding written syntax. -/
theorem ErasedWitness.spelling {S loc r m ws t τ}
    (h : ErasedWitness C S loc r m ws t τ) : ErasedSpelling C S r t := by
  induction h with
  | existing h => exact .existing h
  | contract path decl lookup kind child => exact .contract path decl lookup kind child
  | udvt path name scope top lookup spelling shape child =>
    exact .underlying path name scope top lookup spelling shape child
  | array _ ih => exact .array ih
  | fixed n _ _ ih => exact .fixed n ih
  | mapping _ _ _ ihk ihv => exact .mapping ihk ihv
  | bytesMapping _ ih =>
    exact .mapping (.existing (loc := .memory) (.atom .bytes .bytes (by simp [elabTyW, dynBytesTy]; rfl))) ih
  | stringMapping _ ih =>
    exact .mapping (.existing (loc := .memory) (.atom .string .string (by simp [elabTyW, dynBytesTy]; rfl))) ih
  | function vis mutability params returns _ _ _ => exact .function vis mutability params returns

/-- Source interpretation keeps nominal identity after raw producer erasure. -/
theorem ErasedWitness.source {S loc r m ws t τ}
    (h : ErasedWitness C S loc r m ws t τ) : t.tys S.env S.scope loc = some [τ] := by
  induction h with
  | existing h => exact h.source C
  | contract path decl lookup kind _ =>
    rcases kind with kind | kind <;> simp [Source.Syn.tys, Source.Env.userTy, lookup, kind]
  | udvt path name scope top lookup _ _ _ => simp [Source.Syn.tys, Source.Env.userTy, lookup]
  | array _ ih => simp [Source.Syn.tys, Source.arrayLen, ih]
  | fixed n length _ ih => simp only [Source.Syn.tys, ih, length]
  | mapping _ keyTyped _ _ ih => simp [Source.Syn.tys, keyTyped, ih]
  | bytesMapping _ ih | stringMapping _ ih =>
    simp [Source.Syn.tys, Source.Env.keyTy, Source.Elem.ty, ih]
  | function _ _ _ _ hp hr _ => simp [Source.Syn.tys, hp, hr]

/-- Raw elaboration derives the complete rows for nested erased types. -/
theorem ErasedWitness.producer {S loc r m ws t τ}
    (h : ErasedWitness C S loc r m ws t τ) : elabTyW C r = .ok (m, ws) := by
  induction h with
  | existing h => exact h.producer C
  | contract _ _ _ _ child | udvt _ _ _ _ _ _ _ child => exact child
  | array _ ih | fixed _ _ _ ih => rw [elabTyW, ih]; rfl
  | mapping _ _ _ ihk ihv => exact elab_mapping_rows C ihk ihv
  | bytesMapping _ ih | stringMapping _ ih => simp [elabTyW, dynBytesTy, ih]; rfl
  | function _ _ _ _ _ _ child => exact child

/-- Actual declaration inference uses the Source side of the erasure witness,
not the producer's erased primitive as a substitute for nominal identity. -/
theorem ErasedWitness.infer_decl {S loc raw model rows t τ}
    (h : ErasedWitness C S loc raw model rows t τ) (L : List (String × STy))
    (x : String) (l : Option Source.DataLoc) (hloc : l.getD .memory = loc)
    {a : Syn .expr} {σ : STy} {d : Typed (S.at L) a σ}
    (child : Typed.infer (S.at L) a = some ⟨σ, d⟩)
    (location : Source.locOK τ l true = true)
    (conversion : σ.implicit S.isBase S.mapFree τ = true) :
    ∃ sd, Source.StmtD.inferSimple S (k := .body) L
      (.declVar (.varDecl t l x) (.some a)) = some ⟨(x, τ) :: L, sd⟩ := by
  have ht : t.ty S.env S.scope (l.getD .memory) = some τ := by
    simp only [Source.Syn.ty, hloc, h.source C]
  exact ⟨_, infer_declInit S L x ht location child conversion⟩

/-- Selected type observations, not equality of all metadata consumers. In
particular `sameShape` and membership tests may distinguish the original rows. -/
def rowObservation (rows : List (String × Nat)) (key : String) :
    Nat × List (Option Nat) × Option String :=
  ((Semantics.lookupBy key rows).getD 256,
    ["#address", "#bytes", "#enum", "#string", "#hash"].map
      (fun marker => Semantics.lookupBy (key ++ marker) rows), fnRow? rows key)

/-- Structural positions encoded in local rows. Struct member layouts instead
come from the contract's `structWidths`; no field-layout claim is made here. -/
def metadataPositions : Ty → List String
  | .prim _ | .ref (.struct _) => [""]
  | .ref (.array t) | .ref (.fixed t _) =>
      "" :: (metadataPositions t).map ("[]" ++ ·)
  | .ref (.mapping _ t) => "" :: "{}" :: (metadataPositions t).map ("[]" ++ ·)

/-- Local child observation equations permit retained, noncanonical rows.
This is not a producer admission predicate or a decoder-success assumption. -/
def RetainedRows (model : Ty) (canonical retained : List (String × Nat)) : Prop :=
  ∀ key ∈ metadataPositions model, rowObservation canonical key = rowObservation retained key

instance (model : Ty) (canonical retained : List (String × Nat)) :
    Decidable (RetainedRows model canonical retained) := List.decidableBAll _ _

theorem RetainedRows.refl (model : Ty) (rows : List (String × Nat)) :
    RetainedRows model rows rows := fun _ _ => rfl

/-- Semantic witnesses fix Source identity; observations fix the corresponding
local type information. Every retained row remains in the indexed `LocalTy`.
The scalar's explicit width takes precedence over a width row. -/
inductive RetainedBinding : LocalTy → STy → Prop where
  | existing {binding τ} : Binding binding τ → RetainedBinding binding τ
  | scalar (C : Contract) (S : Source.Ctx) {raw p canonical t τ bits rows} :
      ErasedWitness C S .memory raw (.prim p) canonical t τ →
      RetainedRows (.prim p) canonical (("", bits) :: rows) →
      RetainedBinding (.val p bits rows) τ
  | storage (C : Contract) (S : Source.Ctx) {raw ref canonical t τ rows} :
      ErasedWitness C S .storage raw (.ref ref) canonical t τ →
      RetainedRows (.ref ref) canonical rows → RetainedBinding (.alias ref rows) τ
  | memory (C : Contract) (S : Source.Ctx) (loc : Source.DataLoc)
      {raw ref canonical t τ rows} :
      (loc = .memory ∨ loc = .calldata) →
      ErasedWitness C S loc raw (.ref ref) canonical t τ →
      RetainedRows (.ref ref) canonical rows → RetainedBinding (.mem ref rows) τ

/-- Pointwise retained correspondence preserves name order and shadowing. -/
inductive RetainedContext : ECtx → List (String × STy) → Prop where
  | nil : RetainedContext [] []
  | cons (x : String) {binding τ bindings source} : RetainedBinding binding τ →
      RetainedContext bindings source → RetainedContext ((x, binding) :: bindings) ((x, τ) :: source)

/-- Scalar captures extend actual Source inference and retained correspondence,
including erased nominal types and nonempty rows. Only child equations are inputs. -/
theorem scalar_retained_context_outcome (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {registry : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {raw p canonical stx τ σ bits} {d : Typed (S.at L) a σ}
    {t : TExpr C locals.toNCtx.ctx} {v : Val C locals.toNCtx.ctx p}
    (witness : ErasedWitness C S .memory raw (.prim p) canonical stx τ)
    (child : CallSpellExt.ExprX T registry e a ∧ Typed.infer (S.at L) a = some ⟨σ, d⟩)
    (location : Source.locOK τ none true = true)
    (conversion : σ.implicit S.isBase S.mapFree τ = true)
    (ht : synth C locals.toNCtx e = .ok t) (hv : t.toVal? = some ⟨p, v⟩)
    (hw : widthIn C locals e = bits)
    (rows : RetainedRows (.prim p) canonical (("", bits) :: scalarShape C locals e))
    (context : RetainedContext locals L) (outcome : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .val p bits (scalarShape C locals e)) :: locals ∧
      RetainedContext locals' ((toString x, τ) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl stx none (toString x)) (.some a)) = some ⟨(toString x, τ) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, τ) :: L)) (.ident (toString x)) = some ⟨τ, d'⟩ := by
  rcases outcome.scalar_shape C ht hv hw with kept | ⟨x, output, spelling, bindings⟩
  · exact Or.inl kept
  · subst locals'
    exact Or.inr ⟨x, output, spelling, rfl, .cons _ (.scalar C S witness rows) context,
      witness.infer_decl C L _ none rfl child.2 location conversion,
      infer_capture S L _ τ (Syn.ident (toString x)).nodes.length⟩

/-- Storage captures retain every metadata row while deriving the
actual Source declaration and context extension, including erased nominal components. -/
theorem storage_retained_context_outcome (S : Source.Ctx) (L : List (String × STy))
    {T : Tables} {registry : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {raw ref canonical stx τ σ} {d : Typed (S.at L) a σ}
    {path : SPath C locals.toNCtx.ctx (.ref ref)}
    (witness : ErasedWitness C S .storage raw (.ref ref) canonical stx τ)
    (child : CallSpellExt.ExprX T registry e a ∧ Typed.infer (S.at L) a = some ⟨σ, d⟩)
    (synthesis : synth C locals.toNCtx e = .ok (.path (.ref ref) path))
    (location : Source.locOK τ (some .storage) true = true)
    (conversion : σ.implicit S.isBase S.mapFree τ = true)
    (rows : RetainedRows (.ref ref) canonical (exprShape C locals e))
    (context : RetainedContext locals L) (outcome : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .alias ref (exprShape C locals e)) :: locals ∧
      RetainedContext locals' ((toString x, τ) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl stx (some .storage) (toString x)) (.some a)) = some ⟨(toString x, τ) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, τ) :: L)) (.ident (toString x)) = some ⟨τ, d'⟩ := by
  rcases outcome.storage_shape C synthesis with kept | ⟨x, output, spelling, bindings⟩
  · exact Or.inl kept
  · subst locals'
    exact Or.inr ⟨x, output, spelling, rfl, .cons _ (.storage C S witness rows) context,
      witness.infer_decl C L _ (some .storage) rfl child.2 location conversion,
      infer_capture S L _ τ (Syn.ident (toString x)).nodes.length⟩

/-- Memory captures retain every metadata row while deriving the
actual Source declaration and context extension, including erased nominal components. -/
theorem memory_retained_context_outcome (S : Source.Ctx) (L : List (String × STy))
    (loc : Source.DataLoc) (admitted : loc = .memory ∨ loc = .calldata)
    {T : Tables} {registry : CallSpellExt.Registry} {e : RawExpr} {a : Syn .expr}
    {locals locals' : ECtx} {next next' : Nat} {out : SProg C × RawExpr}
    {raw ref canonical stx τ σ} {d : Typed (S.at L) a σ}
    {path : MPath C locals.toNCtx.ctx (.ref ref)}
    (witness : ErasedWitness C S loc raw (.ref ref) canonical stx τ)
    (child : CallSpellExt.ExprX T registry e a ∧ Typed.infer (S.at L) a = some ⟨σ, d⟩)
    (synthesis : synth C locals.toNCtx e = .ok (.mpath (.ref ref) path))
    (location : Source.locOK τ (some loc) true = true)
    (conversion : σ.implicit S.isBase S.mapFree τ = true)
    (rows : RetainedRows (.ref ref) canonical (exprShape C locals e))
    (context : RetainedContext locals L) (outcome : Outcome C e locals next out locals' next') :
    (out = ([], e) ∧ locals' = locals) ∨ ∃ x : Var,
      out.2 = .name (toString x) ∧ Var.ofName (toString x) = x ∧
      locals' = (toString x, .mem ref (exprShape C locals e)) :: locals ∧
      RetainedContext locals' ((toString x, τ) :: L) ∧
      (∃ sd, Source.StmtD.inferSimple S (k := .body) L
        (.declVar (.varDecl stx (some loc) (toString x)) (.some a)) = some ⟨(toString x, τ) :: L, sd⟩) ∧
      ∃ d', Typed.infer (S.at ((toString x, τ) :: L)) (.ident (toString x)) = some ⟨τ, d'⟩ := by
  rcases outcome.memory_shape C synthesis with kept | ⟨x, output, spelling, bindings⟩
  · exact Or.inl kept
  · subst locals'
    exact Or.inr ⟨x, output, spelling, rfl, .cons _ (.memory C S loc admitted witness rows) context,
      witness.infer_decl C L _ (some loc) rfl child.2 location conversion,
      infer_capture S L _ τ (Syn.ident (toString x)).nodes.length⟩

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
