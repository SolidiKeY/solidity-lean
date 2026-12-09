import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.UdvtInferV2

/-!
Controls for actual captures of UDVT `wrap` and `unwrap` under Source inference v2.
`type W is address; type V is address;`. The frontend spells both conversions over an
`address` underlying type as the raw cast `address(a)`, which the producer captures; the
registry entry says which conversion the cast is. Every run below is the actual
`captureExpr`, proved here, not assumed.
-/

namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.UdvtInferV2
open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source Source.InferV2

private def C : Contract := { vars := [] }
private def W : Decl := ⟨.udvt, "W", none, true, .udvt "W" .address⟩
private def V : Decl := ⟨.udvt, "V", none, true, .udvt "V" .address⟩
private def S : Source.Ctx := { env := ⟨[W, V]⟩, scope := none, locals := [] }
private def wTy : STy := .udvt ⟨none, "W"⟩
private def vTy : STy := .udvt ⟨none, "V"⟩
private def aTy : STy := .address false
private def wSyn : Syn .typeName := .userType ⟨"W", []⟩
private def vSyn : Syn .typeName := .userType ⟨"V", []⟩
private def aSyn : Syn .typeName := .elem .address

/-- The raw cast `address(x)`. -/
private def cast (x : String) : RawExpr := .call "address" [.name x]
/-- The registered spelling of the cast as `T.wrap(x)`. -/
private def wrapR (T : String) : CallSpellExt.Registry := [⟨"address", fun
  | [.name y] => some (wrapE T (.ident y))
  | _ => none⟩]
/-- The registered spelling of the cast as `T.unwrap(x)`. -/
private def unwrapR (T : String) : CallSpellExt.Registry := [⟨"address", fun
  | [.name y] => some (unwrapE T (.ident y))
  | _ => none⟩]

/-! ## The actual runs: `address(a)` to `se1`, then `address(se1)` to `se2` -/

private def slot : LocalTy := .val .uint 256 addressRows
private def ec : ECtx := [("a", slot)]
private def ec1 : ECtx := ("se1", slot) :: ec
private def ec2 : ECtx := ("se2", slot) :: ec1

private theorem cast_bytes (Γ : ECtx) (x : String) : bytesOf? C Γ (cast x) = none := by
  unfold cast
  rw [bytesOf?_call, show bytesTy? "address" = none from
    (FunctionTypeRoundTrip.bytesTy?_mk _).trans (by decide)]
  rfl

private theorem cast_width (Γ : ECtx) (x : String) : widthIn C Γ (cast x) = 256 := by
  have narrow : narrowTy? "address" = none :=
    (FunctionTypeRoundTrip.narrowTy?_mk _).trans (by decide)
  have plain : castTy? "address" = none := by unfold castTy?; rw [narrow]; rfl
  have step : intTyOf C Γ (.call "address" [.name x]) =
      (match castTy? "address", Semantics.lookupBy "address" C.funs with
      | some t, _ => some t
      | none, some d =>
        match d.ret with
        | some (r, .prim p) => some (p, (Semantics.lookupBy r d.widths).getD 256)
        | _ => some (.uint, 256)
      | none, none => some (.uint, 256)) := rfl
  unfold widthIn cast
  rw [step, plain]; rfl

/-- Synthesis of the cast of the head scalar of a context. -/
local macro "cast_synth " Γ:term ", " x:term : tactic => `(tactic| (
  have name : synth C (ECtx.toNCtx $Γ) (.name $x) = .ok (.val .uint (.simple (.local .here))) := by
    rw [synth]; rfl
  have chk : check C (ECtx.toNCtx $Γ) .uint (.name $x) = .ok (.simple (.local .here)) := by
    rw [check]
    · simp only [checkVia, name, bind, Except.bind, pure, Except.pure, TExpr.toVal?]
      rfl
    all_goals intros; contradiction
  have lit : ∃ s, litAt C (ECtx.toNCtx $Γ) .uint (2 ^ 160) = .ok s := by
    unfold litAt; split
    · exact ⟨_, rfl⟩
    · next h => exact absurd h (by decide +kernel)
  obtain ⟨s, lit⟩ := lit
  unfold cast
  rw [synth]
  simp only [RawExpr.litVal?, chk, lit, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩))

/-- The cast keeps one address marker. -/
local macro "cast_shape " Γ:term ", " x:term : tactic => `(tactic| (
  have h1 : widthPath? C $Γ (.call "address" [.name $x]) = none := rfl
  have h2 : exprShape C $Γ (.call "address" [.name $x]) = [] := rfl
  have h3 : ((rawFnTyOfExpr? C $Γ (.call "address" [.name $x])).orElse
      fun _ => fnTyOfExpr C $Γ (.call "address" [.name $x])) = none := rfl
  have h4 := cast_bytes $Γ $x
  have h5 : markOf? C $Γ "#enum" (.call "address" [.name $x]) = none := rfl
  have h6 : markOf? C $Γ "#address" (.call "address" [.name $x]) = some 20 := rfl
  unfold cast at *
  simp only [scalarShape, h1, h2, h3, h4, h5, h6, List.forIn_cons, List.forIn_nil, Id.run,
    bind, pure]
  rfl))

/-- The actual capture run of the cast at counter `n`. -/
local macro "cast_run " Γ:term ", " x:term ", " synth:term : tactic => `(tactic| (
  obtain ⟨v, selected⟩ := $synth
  refine ⟨_, v, selected, rfl, ?_⟩
  have h1 : widthPath? C $Γ (.call "address" [.name $x]) = none := rfl
  have h2 : exprShape C $Γ (.call "address" [.name $x]) = [] := rfl
  have h3 : ((rawFnTyOfExpr? C $Γ (.call "address" [.name $x])).orElse
      fun _ => fnTyOfExpr C $Γ (.call "address" [.name $x])) = none := rfl
  have h4 := cast_bytes $Γ $x
  have h5 : markOf? C $Γ "#enum" (.call "address" [.name $x]) = none := rfl
  have h6 : markOf? C $Γ "#address" (.call "address" [.name $x]) = some 20 := rfl
  have h7 := cast_width $Γ $x
  unfold cast at *
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [RawExpr.isLit, Bool.false_or, Bool.false_eq_true, if_false]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, selected, TExpr.toVal?,
    h1, h2, h3, h4, h5, h6, h7, List.forIn_cons, List.forIn_nil]
  rfl))

private theorem synth0 : ∃ v, synth C ec.toNCtx (cast "a") = .ok (.val .uint v) := by
  cast_synth ec, "a"
private theorem synth1 : ∃ v, synth C ec1.toNCtx (cast "se1") = .ok (.val .uint v) := by
  cast_synth ec1, "se1"
private theorem shape0 : scalarShape C ec (cast "a") = addressRows := by cast_shape ec, "a"
private theorem shape1 : scalarShape C ec1 (cast "se1") = addressRows := by cast_shape ec1, "se1"

/-- `address(a)` is captured into `se1`. -/
private theorem run0 : ∃ (s : SStmt C) (v : Val C ec.toNCtx.ctx .uint),
    synth C ec.toNCtx (cast "a") = .ok (.val .uint v) ∧
    s = .of ec.toNCtx (.declLocal .uint (.fresh "se" 1) (some v)) ∧
    captureExpr C (cast "a") { funs := [] } (ec, 1) {} =
      .ok ((([s], .name "se1"), (ec1, 2)), {}) := by
  cast_run ec, "a", synth0

/-- `address(se1)` is captured into `se2`; `se1` is a registered capture name, re-captured
because the scope marks it mutable. -/
private theorem run1 : ∃ (s : SStmt C) (v : Val C ec1.toNCtx.ctx .uint),
    synth C ec1.toNCtx (cast "se1") = .ok (.val .uint v) ∧
    s = .of ec1.toNCtx (.declLocal .uint (.fresh "se" 2) (some v)) ∧
    captureExpr C (cast "se1") { funs := [] } (ec1, 2) {} =
      .ok ((([s], .name "se2"), (ec2, 3)), {}) := by
  cast_run ec1, "se1", synth1

/-! ## Witnesses: one raw spelling and row list, three Source readings -/

private theorem pairW :
    ErasedWitness C S .memory (.named "address") .uint addressRows wSyn wTy ∧
    ErasedWitness C S .memory (.named "address") .uint addressRows aSyn aTy :=
  udvt_erasure_pair C S ⟨"W", []⟩ "W" none true .address rfl .address .address rfl
private theorem pairV :
    ErasedWitness C S .memory (.named "address") .uint addressRows vSyn vTy ∧
    ErasedWitness C S .memory (.named "address") .uint addressRows aSyn aTy :=
  udvt_erasure_pair C S ⟨"V", []⟩ "V" none true .address rfl .address .address rfl

private theorem aligned : RetainedRows .uint addressRows (("", 256) :: addressRows) := by decide
private theorem asW : RetainedBinding slot wTy := .scalar C S pairW.1 aligned
private theorem asA : RetainedBinding slot aTy := .scalar C S pairW.2 aligned

/-! ## Positive: `W se1 = W.wrap(a)` over `address a` -/

private def wrapA : Syn .expr := wrapE "W" (.ident "a")

/-- v1 refuses the conversion and so the declaration; v2 types it at `W`, its declaration
premises hold, and the actual slot is retained at `W`. -/
theorem wrap_capture :
    Typed.infer (S.at [("a", aTy)]) wrapA = none ∧
    inferTy (S.at [("a", aTy)]) wrapA = some wTy ∧
    StmtD.inferSimple S (k := .body) [("a", aTy)]
      (.declVar (.varDecl wSyn none "se1") (.some wrapA)) = none ∧
    DeclV2 S [("a", aTy)] wSyn wrapA wTy wTy ∧
    (∃ d, TypedV2.infer (S.at [("se1", wTy), ("a", aTy)]) (.ident "se1") = some (ofV1 ⟨wTy, d⟩)) ∧
    RetainedContext ec1 [("se1", wTy), ("a", aTy)] := by
  obtain ⟨s, v, ht, _, run⟩ := run0
  obtain ⟨_, _, _, _, result⟩ := capture_wrap_v2 C S [("a", aTy)] (Tb := Decode.tablesT)
    (registry := wrapR "W") (T := "W") (a := .ident "a") (τ := wTy) rfl .address .address rfl
    (.claimed rfl rfl) rfl rfl ht rfl (cast_width ec "a") run
  rcases result with ⟨bad, _⟩ | ⟨x, output, _, bindings, refused, premises, read, extend⟩
  · cases bad
  · have name : toString x = "se1" := RawExpr.name.inj output.symm
    rw [name] at refused read extend
    exact ⟨rfl, rfl, refused, premises, read,
      extend (shape0 ▸ aligned) (.cons _ asA .nil)⟩

/-! ## Positive: `address se1 = W.unwrap(a)` over `W a` -/

private def unwrapA : Syn .expr := unwrapE "W" (.ident "a")

theorem unwrap_capture :
    Typed.infer (S.at [("a", wTy)]) unwrapA = none ∧
    inferTy (S.at [("a", wTy)]) unwrapA = some aTy ∧
    StmtD.inferSimple S (k := .body) [("a", wTy)]
      (.declVar (.varDecl aSyn none "se1") (.some unwrapA)) = none ∧
    DeclV2 S [("a", wTy)] aSyn unwrapA aTy aTy ∧
    RetainedContext ec1 [("se1", aTy), ("a", wTy)] := by
  obtain ⟨s, v, ht, _, run⟩ := run0
  obtain ⟨_, _, _, _, result⟩ := capture_unwrap_v2 C S [("a", wTy)] (Tb := Decode.tablesT)
    (registry := unwrapR "W") (T := "W") (a := .ident "a") (τ := aTy) rfl .address .address rfl
    (.claimed rfl rfl) rfl rfl ht rfl (cast_width ec "a") run
  rcases result with ⟨bad, _⟩ | ⟨x, output, _, bindings, refused, premises, _, extend⟩
  · cases bad
  · have name : toString x = "se1" := RawExpr.name.inj output.symm
    rw [name] at refused extend
    exact ⟨rfl, rfl, refused, premises,
      extend (shape0 ▸ aligned) (.cons _ asW .nil)⟩

/-! ## Nested: `V.wrap(W.unwrap(a))` re-tags `W a` through two actual captures -/

private def L1 : List (String × STy) := [("se1", aTy), ("a", wTy)]

/-- **Nested correlation**: the outer conversion over the slot has the type of the nested
original, by the checked correlation and not by evaluating the slot's context. -/
theorem retag_correlated :
    inferTy (S.at L1) (wrapE "V" (.ident "se1")) = inferTy (S.at [("a", wTy)]) (wrapE "V" unwrapA) :=
  inferTy_wrap_captured S [("a", wTy)] (T := "V") (y := "se1") (a := unwrapA) (σ := aTy)
    (by decide) rfl rfl rfl

/-- Both runs: `address se1 = W.unwrap(a); V se2 = V.wrap(se1);`. The second declaration's
type is the v2 type of `V.wrap(W.unwrap(a))`, and all three slots are retained. -/
theorem retag_capture :
    inferTy (S.at [("a", wTy)]) (wrapE "V" unwrapA) = some vTy ∧
    DeclV2 S [("a", wTy)] aSyn unwrapA aTy aTy ∧
    DeclV2 S L1 vSyn (wrapE "V" (.ident "se1")) vTy vTy ∧
    RetainedContext ec2 (("se2", vTy) :: L1) := by
  obtain ⟨_, _, _, first, context1⟩ := unwrap_capture
  have typed : inferTy (S.at L1) (wrapE "V" (.ident "se1")) = some vTy := retag_correlated.trans rfl
  obtain ⟨s, v, ht, _, run⟩ := run1
  obtain ⟨_, _, _, _, result⟩ := capture_wrap_v2 C S L1 (Tb := Decode.tablesT)
    (registry := wrapR "V") (T := "V") (a := .ident "se1") (τ := vTy) rfl .address .address rfl
    (.claimed rfl rfl) rfl typed ht rfl (cast_width ec1 "se1") run
  rcases result with ⟨bad, _⟩ | ⟨x, output, _, bindings, _, premises, _, extend⟩
  · cases bad
  · have name : toString x = "se2" := RawExpr.name.inj output.symm
    rw [name] at extend
    exact ⟨rfl, first, premises, extend (shape1 ▸ aligned) context1⟩

/-! ## Refusals -/

/-- **Mismatched nominal identity**: `V.unwrap(a)` over `W a` has no v2 type, although the
captured slot and its rows are those of the accepted `W.unwrap(a)`. -/
example : inferTy (S.at [("a", wTy)]) (unwrapE "V" (.ident "a")) = none := rfl
example {stx σ τ} : ¬ DeclV2 S [("a", wTy)] stx (unwrapE "V" (.ident "a")) σ τ :=
  fun h => nomatch (show (none : Option STy) = some σ from h.child)
/-- The same refusal by the typing equivalence: the operand is not a `V`. -/
example {τ} : inferTy (S.at [("a", wTy)]) (unwrapE "V" (.ident "a")) ≠ some τ := by
  intro h
  obtain ⟨d, el, hr, _, operand, _⟩ := (inferTy_unwrap_iff rfl).1 h
  obtain rfl : d = V := (List.cons.inj ((lookup_of_resolve S _ "V" _ hr).1.symm.trans rfl)).1
  have h : (some wTy : Option STy) = some (.udvt ⟨none, "V"⟩) := operand
  simp [wTy] at h

/-- **Rejected underlying conversion**: a `W` operand is not wrapped again. -/
example : inferTy (S.at [("a", wTy)]) (wrapE "W" (.ident "a")) = none := rfl
/-- `bool` does not convert to `address`. -/
example : inferTy (S.at [("a", .bool)]) (wrapE "W" (.ident "a")) = none := rfl

/-- **Shared carrier**: the accepted `W.wrap(a)` is refused at `V` and at `address`, whose
witnesses have the same raw spelling, carrier and rows. -/
example : ¬ DeclV2 S [("a", aTy)] vSyn wrapA wTy vTy := fun h => nomatch h.udvt_target
example : ¬ DeclV2 S [("a", aTy)] aSyn wrapA wTy aTy := fun h => nomatch h.udvt_source
/-- The actual run decides the same: declared at `V`, the slot gets no v2 premises. -/
example : ¬ DeclV2 S [("a", aTy)] vSyn wrapA wTy vTy := by
  obtain ⟨s, v, ht, _, run⟩ := run0
  obtain ⟨_, _, result⟩ := capture_erased_scalar_v2 C S [("a", aTy)] (T := Decode.tablesT)
    (registry := wrapR "W") (a := wrapA) (σ := wTy) pairV.1 ⟨.claimed rfl rfl, rfl⟩ ht rfl
    (cast_width ec "a") run
  rcases result with ⟨bad, _⟩ | ⟨_, _, _, _, _, _, premises, _⟩
  · cases bad
  · exact fun h => nomatch premises.2 h
/-- An unwrapped value is not declared at the UDVT. -/
example : ¬ DeclV2 S [("a", wTy)] wSyn unwrapA aTy wTy := fun h => nomatch h.udvt_target

/-- **v1's own refusal** is independent of v2: no v1 type, hence no v1 declaration, for any
target syntax and location. -/
example {t l} : StmtD.inferSimple S (k := .body) [("a", aTy)]
    (.declVar (.varDecl t l "se1") (.some wrapA)) = none :=
  infer_declInit_child_refused S _ _ rfl
/-- **v1 agreement**: for a v1-typed initializer the v2 premises are v1's declaration. -/
example (h : DeclV2 S [("a", wTy)] wSyn (.ident "a") wTy wTy) :
    ∃ sd, StmtD.inferSimple S (k := .body) [("a", wTy)]
      (.declVar (.varDecl wSyn none "se1") (.some (.ident "a"))) =
        some ⟨[("se1", wTy), ("a", wTy)], sd⟩ :=
  (h.v1 "se1" (d := .loc (i := 0) rfl rfl) rfl).2

/-- **Shadowing**: a local named `W` hides the type from the conversion, not from the
declaration's type syntax. -/
example : inferTy (S.at [("W", aTy), ("a", aTy)]) wrapA = none ∧
    wSyn.ty S.env S.scope .memory = some wTy := ⟨rfl, rfl⟩

/-- **Nested refusal**: `V.unwrap(se1)` over the slot of `W.wrap(a)` is refused exactly as
`V.unwrap(W.wrap(a))` is. -/
example : inferTy (S.at [("se1", wTy), ("a", aTy)]) (unwrapE "V" (.ident "se1")) = none :=
  (inferTy_unwrap_captured S [("a", aTy)] (T := "V") (y := "se1") (a := wrapA) (σ := wTy)
    (by decide) rfl rfl rfl).trans rfl
/-- The correlation needs the slot name to differ from the type name. -/
example : inferTy (S.at [("W", aTy), ("a", aTy)]) (wrapE "W" (.ident "W")) = none ∧
    inferTy (S.at [("a", aTy)]) wrapA = some wTy := ⟨rfl, rfl⟩

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.UdvtInferV2
