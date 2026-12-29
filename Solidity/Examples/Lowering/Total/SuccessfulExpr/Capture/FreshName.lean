import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.FreshName
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.IntrinsicLookup
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSelection
/-! Zero-padded user names and canonical fresh names select their own bindings. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.FreshName
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def ec : ECtx := [("pad", .val .bool 256 []), ("se01", .val .uint 8 []),
  ("se1", .val .bool 256 [])]
private def sl : List (String × STy) := [("pad", .bool), ("se01", u8), ("se1", .bool)]
/-- `bool pad; uint8 se01; bool se1;` keeps all raw names and declared types. -/
private theorem context : RetainedContext ec sl :=
  .cons _ (.existing (.scalar (.ofKind .boolean [] rfl)))
    (.cons _ (.existing (.scalar (.ofKind (.integer ⟨false, 8, by decide⟩) [] rfl)))
      (.cons _ (.existing (.scalar (.ofKind .boolean [] rfl))) .nil))
/-- The ordinary `se01` local is captured at width eight. -/
theorem noncanonical_captured : captureExpr C (.name "se01") { funs := [] } (ec, 9) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 9)
      (some (.simple (.local (.there .here)))))], .name "se9"),
      (("se9", .val .uint 8 []) :: ec, 10)), {}) := by
  have named : synth C ec.toNCtx (.name "se01") =
      .ok (.val .uint (.simple (.local (.there .here)))) := by
    rw [synth]
    rfl
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift, RawExpr.isLit, Bool.false_or, Bool.false_eq_true,
    show Var.ofName "se01" = .user "se01" from rfl, ↓reduceIte, ReaderT.bind,
    StateT.bind, StateT.get, ReaderT.pure, StateT.pure, ElabM.lift, StateT.lift,
    Except.bind, Except.pure, named, TExpr.toVal?]
  rfl
/-- Source infers `uint8` for `se01` in the corresponding locals. -/
theorem deep_source : ∃ d, Typed.infer (S.at sl) (.ident "se01") = some ⟨u8, d⟩ := by
  obtain ⟨τ, _, found, d, inferred⟩ :=
    context.infer_lookup S "se01" (binding := .val .uint 8 []) rfl
  have same : u8 = τ := Option.some.inj found
  cases same
  exact ⟨d, inferred⟩
/-- Both lookups select the Boolean `se1` slot, distinct from the user local `se01`. -/
theorem distinct_selection :
    NCtx.lookupTy (Var.ofName "se1") ec.toNCtx = some (.val .bool) ∧
    Semantics.lookupBy "se1" ec = some (.val .bool 256 []) ∧
    Var.ofName "se01" = .user "se01" ∧ Var.ofName "se1" = .fresh "se" 1 ∧
    "se01" ≠ "se1" := by decide
/-- Source still infers the distinct identifier `se1` as bool. -/
theorem distinct_source : ∃ d, Typed.infer (S.at sl) (.ident "se1") = some ⟨.bool, d⟩ := by
  obtain ⟨τ, _, found, d, inferred⟩ := context.infer_lookup S "se1" (binding := .val .bool 256 []) rfl
  have same : STy.bool = τ := Option.some.inj found
  cases same
  exact ⟨d, inferred⟩
/-- The unguarded canonical name passes through in the same mixed context. -/
example : captureExpr C (.name "se1") { funs := [] } (ec, 9) {} =
    .ok ((([], .name "se1"), (ec, 9)), {}) :=
  (capture_fresh_name_lookup C S sl ec context "se1" "se" 1 _ 9 {}
    (binding := .val .bool 256 []) rfl rfl rfl).1
/-- Synthesis selects the Boolean binding of canonical `se1`. -/
theorem canonical_synth : synth C ec.toNCtx (.name "se1") =
    .ok (.val .bool (.simple (.local (.there (.there .here))))) := by
  rw [synth]
  rfl
/-- Marking `se1` mutable captures its Boolean binding, with its width and shape. -/
theorem guarded_capture : captureExpr C (.name "se1")
    { funs := [], mutableFreshNames := ["se1"] } (ec, 2) {} =
    .ok ((([.of ec.toNCtx (.declLocal .bool (.fresh "se" 2)
      (some (.simple (.local (.there (.there .here))))))], .name "se2"),
      (("se2", .val .bool 256 []) :: ec, 3)), {}) := by
  exact capture_guarded_scalar_eq C "se1" "se" 1 _ ec 2 {} .bool
    (.simple (.local (.there (.there .here)))) rfl rfl canonical_synth
/-- An inlined range containing index one also disables `se1` passthrough. -/
theorem inlined_capture : captureExpr C (.name "se1")
    { funs := [], inlined := [(1, 2)] } (ec, 2) {} =
    captureExpr C (.name "se1") { funs := [], mutableFreshNames := ["se1"] } (ec, 2) {} := by
  rw [guarded_capture]
  exact capture_guarded_scalar_eq C "se1" "se" 1 _ ec 2 {} .bool
    (.simple (.local (.there (.there .here)))) rfl rfl canonical_synth
/-- Unguarded canonical passthrough does not require the name to be bound. -/
example : captureExpr C (.name "se1") { funs := [] } ([], 9) {} =
    .ok ((([], .name "se1"), ([], 9)), {}) :=
  (capture_fresh_name_missing C [] [] .nil "se1" "se" 1 _ 9 {} rfl rfl rfl).1
/-- Source refuses missing `se01` in this concrete empty environment. -/
theorem missing_source_refused : Typed.infer S (.ident "se01") = none := by rfl
private theorem missing_se01 (sc : ElabScope) :
    captureExpr C (.name "se01") sc ([], 9) {} = .error "unknown name se01" := by
  have hs : synth C (ECtx.toNCtx []) (.name "se01") = .error "unknown name se01" := by
    rw [synth]
    rfl
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read]
  simp only [show Var.ofName "se01" = .user "se01" from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, hs]
/-- The ordinary missing name is refused in an unguarded scope. -/
theorem missing_refused : captureExpr C (.name "se01") { funs := [] } ([], 9) {} =
    .error "unknown name se01" :=
  missing_se01 _
/-- Capture refuses the missing `se01` in this scope with `se01` marked mutable. -/
theorem missing_guarded_refused : captureExpr C (.name "se01")
    { funs := [], mutableFreshNames := ["se01"] } ([], 9) {} =
      .error "unknown name se01" :=
  missing_se01 _
/-- Exact-string freshness accepts `se1` beside `se01`; it does not assert parsed-name uniqueness. -/
theorem freshness_distinction : checkFresh C [("se01", .val .uint 8 [])] "se1" = .ok () ∧
    checkFresh C [("se1", .val .uint 8 [])] "se1" =
      .error "se1 is already declared, or names a state variable" := ⟨rfl, rfl⟩
/-- Actual synthesis and Source inference agree on the Boolean type of `se1`. -/
theorem synth_agrees_with_source : (∃ v, synth C ec.toNCtx (.name "se1") = .ok (.val .bool v)) ∧
    (∃ d, Typed.infer (S.at sl) (.ident "se1") = some ⟨.bool, d⟩) :=
  ⟨(selected_scalar_child_classification C S ec sl context "se1" .bool
    distinct_selection.1).1, distinct_source⟩
/-- A distinct spelling cannot read as the same generated name as `se1`. -/
theorem alias_branch : ¬ ∃ y : String, y ≠ "se1" ∧ Var.ofName y = Var.ofName "se1" := by
  rintro ⟨y, distinct, same⟩
  have printed : toString (Var.ofName y) = y := by
    unfold Var.ofName
    split
    · split
      · next canonical => exact canonical.symm
      · rfl
    · rfl
  exact distinct (printed.symm.trans (congrArg toString same))
/-- The `se2` binding agrees with the width and scalar shape of `se1` and passes freshness. -/
theorem captured_selection :
    ("se2", .val .uint 256 []) :: ec =
      ("se2", .val .uint (widthIn C ec (.name "se1")) (scalarShape C ec (.name "se1"))) :: ec ∧
    checkFresh C ec "se2" = .ok () := ⟨rfl, rfl⟩
/-- A name absent from every parsed local has no intrinsic selection. -/
example : ec.toNCtx.lookupTy (Var.ofName "se9") = none :=
  (lookupTy_none_iff "se9" ec).mpr (by decide)
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.FreshName
