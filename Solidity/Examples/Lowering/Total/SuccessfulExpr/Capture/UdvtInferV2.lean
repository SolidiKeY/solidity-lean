import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.UdvtInferV2

/-!
Controls for actual captures of UDVT `wrap` and `unwrap` under Source inference v2, with
`type W is address; type V is address;`. The raw cast `address(a)` is what the producer
captures; a registry entry models which conversion it spells. Both `captureExpr` runs are
proved here, not assumed.
-/

namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.UdvtInferV2
open Solidity.Correctness.Lowering.Total Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source Source.InferV2
private def C : Contract := { vars := [] }
private def S : Source.Ctx :=
  { env := ⟨[⟨.udvt, "W", none, true, .udvt "W" .address⟩, ⟨.udvt, "V", none, true, .udvt "V" .address⟩]⟩,
    scope := none, locals := [] }
private def wTy : STy := .udvt ⟨none, "W"⟩
private def vTy : STy := .udvt ⟨none, "V"⟩
private def aTy : STy := .address false
private def wSyn : Syn .typeName := .userType ⟨"W", []⟩
private def aSyn : Syn .typeName := .elem .address
private def cast (x : String) : RawExpr := .call "address" [.name x]
/-- The cast spelled as the conversion `T.m(x)`. -/
private def reg (T m : String) : CallSpellExt.Registry := [⟨"address", fun
  | [.name y] => some (.call (.member (.ident T) m) (.positional (.cons (.ident y) .nil)))
  | _ => none⟩]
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
/-- The actual capture of the cast of the head scalar `x` of `Γ`, with its synthesis. -/
local macro "cast_run " Γ:term ", " x:term ", " n:term : tactic => `(tactic| (
  have name : synth C (ECtx.toNCtx $Γ) (.name $x) = .ok (.val .uint (.simple (.local .here))) := by
    rw [synth]; rfl
  have chk : check C (ECtx.toNCtx $Γ) .uint (.name $x) = .ok (.simple (.local .here)) := by
    rw [check]
    · simp only [checkVia, name, bind, Except.bind, pure, Except.pure, TExpr.toVal?]; rfl
    all_goals intros; contradiction
  obtain ⟨s, lit⟩ : ∃ s, litAt C (ECtx.toNCtx $Γ) .uint (2 ^ 160) = .ok s := by
    unfold litAt; split
    · exact ⟨_, rfl⟩
    · next h => exact absurd h (by decide +kernel)
  obtain ⟨v, selected⟩ : ∃ v, synth C (ECtx.toNCtx $Γ) (.call "address" [.name $x]) =
      .ok (.val .uint v) := by
    rw [synth]; simp only [RawExpr.litVal?, chk, lit, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  refine ⟨.of (ECtx.toNCtx $Γ) (.declLocal .uint (.fresh "se" $n) (some v)), v, selected, ?_⟩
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
private theorem run0 : ∃ (s : SStmt C) (v : Val C ec.toNCtx.ctx .uint), synth C ec.toNCtx (cast "a") = .ok (.val .uint v) ∧
    captureExpr C (cast "a") { funs := [] } (ec, 1) {} =
      .ok ((([s], .name "se1"), (ec1, 2)), {}) := by cast_run ec, "a", 1
/-- `address(a)` is captured into `se1`, then `address(se1)` into `se2`. -/
private theorem run1 : ∃ (s : SStmt C) (v : Val C ec1.toNCtx.ctx .uint), synth C ec1.toNCtx (cast "se1") = .ok (.val .uint v) ∧
    captureExpr C (cast "se1") { funs := [] } (ec1, 2) {} =
      .ok ((([s], .name "se2"), (ec2, 3)), {}) := by cast_run ec1, "se1", 2
private theorem pairW :
    ErasedWitness C S .memory (.named "address") .uint addressRows wSyn wTy ∧
    ErasedWitness C S .memory (.named "address") .uint addressRows aSyn aTy :=
  udvt_erasure_pair C S ⟨"W", []⟩ "W" none true .address rfl .address .address rfl
private theorem aligned : RetainedRows .uint addressRows (("", 256) :: addressRows) := by decide
private theorem asW : RetainedBinding slot wTy := .scalar C S pairW.1 aligned
private theorem asA : RetainedBinding slot aTy := .scalar C S pairW.2 aligned
private theorem fresh_slot {L stx a τ Γ y s e}
    (h : ConvSlot C S L stx a τ .uint (widthIn C Γ e) addressRows e Γ ([s], .name y)
      ((y, slot) :: Γ)) (prior : RetainedContext Γ L) :
    StmtD.inferSimple S (k := .body) L (.declVar (.varDecl stx none y) (.some a)) = none ∧
    DeclV2 S L stx a τ τ ∧ RetainedContext ((y, slot) :: Γ) ((y, τ) :: L) := by
  rcases h with ⟨bad, _⟩ | ⟨x, output, _, bindings, refused, premises, _, extend⟩
  · cases bad
  · obtain rfl : y = toString x := RawExpr.name.inj output
    obtain ⟨_, w, sh⟩ := LocalTy.val.inj (Prod.mk.inj (List.cons.inj bindings).1).2
    exact ⟨refused, premises, extend (by rw [← w, ← sh]; exact aligned) prior⟩
private def wrapA : Syn .expr := wrapE "W" (.ident "a")
private def unwrapA : Syn .expr := unwrapE "W" (.ident "a")
private def L1 : List (String × STy) := [("se1", aTy), ("a", wTy)]
/-- **`W se1 = W.wrap(a)`** over `address a`: v1 refuses the conversion and the declaration;
v2 types it at `W`, its premises hold, and the actual slot is retained at `W`. -/
theorem wrap_capture : Typed.infer (S.at [("a", aTy)]) wrapA = none ∧
    inferTy (S.at [("a", aTy)]) wrapA = some wTy ∧
    StmtD.inferSimple S (k := .body) [("a", aTy)]
      (.declVar (.varDecl wSyn none "se1") (.some wrapA)) = none ∧
    DeclV2 S [("a", aTy)] wSyn wrapA wTy wTy ∧
    RetainedContext ec1 [("se1", wTy), ("a", aTy)] := by
  obtain ⟨s, v, ht, run⟩ := run0
  exact ⟨rfl, rfl, fresh_slot (capture_wrap_v2 C (S := S) (L := [("a", aTy)])
    (Tb := Decode.tablesT) (registry := reg "W" "wrap") (τ := wTy) rfl .address .address rfl
    (.claimed rfl rfl) rfl rfl ht rfl rfl run).2.2.2.2 (.cons _ asA .nil)⟩
/-- **`address se1 = W.unwrap(a)`** over `W a`. -/
theorem unwrap_capture : inferTy (S.at [("a", wTy)]) unwrapA = some aTy ∧
    StmtD.inferSimple S (k := .body) [("a", wTy)]
      (.declVar (.varDecl aSyn none "se1") (.some unwrapA)) = none ∧
    DeclV2 S [("a", wTy)] aSyn unwrapA aTy aTy ∧ RetainedContext ec1 L1 := by
  obtain ⟨s, v, ht, run⟩ := run0
  exact ⟨rfl, fresh_slot (capture_unwrap_v2 C (S := S) (L := [("a", wTy)])
    (Tb := Decode.tablesT) (registry := reg "W" "unwrap") (τ := aTy) rfl .address .address rfl
    (.claimed rfl rfl) rfl rfl ht rfl rfl run).2.2.2.2 (.cons _ asW .nil)⟩
/-- **v1's refusal derived**: `W` resolves to the UDVT declaration, so v1 types neither
`W.wrap(a)` nor `W.unwrap(a)` (`conversion_v1_refused`). -/
theorem conversion_refused_derived : Typed.infer (S.at [("a", aTy)]) wrapA = none ∧
    Typed.infer (S.at [("a", wTy)]) unwrapA = none :=
  ⟨conversion_v1_refused _ (.inl rfl) rfl (udvt_varTy_none _ _ _ _ _),
    conversion_v1_refused _ (.inr rfl) rfl (udvt_varTy_none _ _ _ _ _)⟩
/-- `W se1 = W.wrap(a)` again, with v1's refusal derived from the resolution of `W`
(`capture_wrap_resolved`). -/
theorem wrap_capture_resolved : RetainedContext ec1 [("se1", wTy), ("a", aTy)] := by
  obtain ⟨s, v, ht, run⟩ := run0
  exact (fresh_slot (capture_wrap_resolved C (S := S) (L := [("a", aTy)])
    (Tb := Decode.tablesT) (registry := reg "W" "wrap") (τ := wTy) rfl .address .address rfl
    (.claimed rfl rfl) rfl ht rfl rfl run).2.2.2.2 (.cons _ asA .nil)).2.2
/-- **Nested correlation**: `V.wrap(se1)` over the slot has the type of `V.wrap(W.unwrap(a))`,
by the checked correlation and not by evaluating in the slot's context. -/
theorem retag_correlated : inferTy (S.at L1) (wrapE "V" (.ident "se1")) =
    inferTy (S.at [("a", wTy)]) (wrapE "V" unwrapA) :=
  inferTy_wrap_captured S [("a", wTy)] (σ := aTy) (by decide) rfl rfl rfl
/-- **`address se1 = W.unwrap(a); V se2 = V.wrap(se1);`**: both actual runs. The second slot
has the v2 type of `V.wrap(W.unwrap(a))` and all three slots are retained. -/
theorem retag_capture : inferTy (S.at [("a", wTy)]) (wrapE "V" unwrapA) = some vTy ∧
    DeclV2 S L1 (.userType ⟨"V", []⟩) (wrapE "V" (.ident "se1")) vTy vTy ∧
    RetainedContext ec2 (("se2", vTy) :: L1) := by
  obtain ⟨s, v, ht, run⟩ := run1
  have slot := fresh_slot (capture_wrap_v2 C (S := S) (L := L1) (Tb := Decode.tablesT)
    (registry := reg "V" "wrap") (τ := vTy) rfl .address .address rfl (.claimed rfl rfl) rfl
    (retag_correlated.trans rfl) ht rfl rfl run).2.2.2.2 unwrap_capture.2.2.2
  exact ⟨rfl, slot.2⟩

/-! ## Refusals -/
/-- **Mismatched nominal identity**: `V.unwrap(a)` over `W a` has no v2 type and no premises. -/
example : inferTy (S.at [("a", wTy)]) (unwrapE "V" (.ident "a")) = none := rfl
example {stx σ τ} : ¬ DeclV2 S [("a", wTy)] stx (unwrapE "V" (.ident "a")) σ τ :=
  fun h => nomatch (show (none : Option STy) = some σ from h.child)
/-- **Rejected underlying conversion**: a `W` or a `bool` operand is not wrapped. -/
example : inferTy (S.at [("a", wTy)]) wrapA = none ∧
    inferTy (S.at [("a", .bool)]) wrapA = none := ⟨rfl, rfl⟩
/-- **Shared carrier**: the accepted `W.wrap(a)` is refused at `V` and at `address`, and the
accepted `W.unwrap(a)` at `W`, although every witness has the same spelling and rows. -/
example : ¬ DeclV2 S [("a", aTy)] (.userType ⟨"V", []⟩) wrapA wTy vTy := fun h => nomatch h.udvt_target
example : ¬ DeclV2 S [("a", aTy)] aSyn wrapA wTy aTy := fun h => nomatch h.udvt_source
example : ¬ DeclV2 S [("a", wTy)] wSyn unwrapA aTy wTy := fun h => nomatch h.udvt_target
/-- **v1's own refusal** needs no v2 fact: no v1 type, no v1 declaration, at any target. -/
example {t l} : StmtD.inferSimple S (k := .body) [("a", aTy)]
    (.declVar (.varDecl t l "se1") (.some wrapA)) = none := infer_declInit_child_refused S _ _ rfl
/-- **v1 agreement**: for a v1-typed initializer the v2 premises are v1's declaration. -/
example : ∃ sd, StmtD.inferSimple S (k := .body) [("a", wTy)]
    (.declVar (.varDecl wSyn none "se1") (.some (.ident "a"))) =
      some ⟨[("se1", wTy), ("a", wTy)], sd⟩ :=
  ((⟨rfl, rfl, rfl, rfl⟩ : DeclV2 S [("a", wTy)] wSyn (.ident "a") wTy wTy).v1 "se1"
    (d := .loc (i := 0) rfl rfl) rfl).2
/-- **Shadowing**: a local named `W` hides the type from the conversion, not from the
declaration's type syntax; so the correlation needs a slot name other than the type's. -/
example : inferTy (S.at [("W", aTy), ("a", aTy)]) wrapA = none ∧
    wSyn.ty S.env S.scope .memory = some wTy := ⟨rfl, rfl⟩
/-- **Nested refusal**: `V.unwrap(se1)` over the slot of `W.wrap(a)` is refused exactly as
`V.unwrap(W.wrap(a))` is. -/
example : inferTy (S.at [("se1", wTy), ("a", aTy)]) (unwrapE "V" (.ident "se1")) = none :=
  (inferTy_unwrap_captured S [("a", aTy)] (a := wrapA) (σ := wTy) (by decide) rfl rfl rfl).trans rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.UdvtInferV2
