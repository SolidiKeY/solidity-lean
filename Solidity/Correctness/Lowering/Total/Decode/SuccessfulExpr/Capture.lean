import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr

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
        some ⟨(x, τ) :: L, .declInit ht hl d hi⟩ := by
  simp only [Source.StmtD.inferSimple]
  split
  · rename_i u hu
    have eq : u = τ := Option.some.inj (hu.symm.trans ht)
    subst u
    simp only [hl, he, hi, ↓reduceDIte, Option.bind_some]
  · rename_i hu
    cases hu.symm.trans ht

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

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
