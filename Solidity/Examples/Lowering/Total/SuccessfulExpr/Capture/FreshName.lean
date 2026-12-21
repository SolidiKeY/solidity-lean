import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Parsed fresh names retain their spelling; intrinsic aliases are classified rather than excluded. -/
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
/-- Unguarded `se01` is kept at arbitrary depth with its noncanonical spelling. -/
theorem noncanonical_kept : captureExpr C (.name "se01") { funs := [] } (ec, 9) {} =
    .ok ((([], .name "se01"), (ec, 9)), {}) :=
  capture_fresh_name_kept C "se01" "se" 1 _ _ _ _ rfl rfl
/-- The kept `se01` actually infers uint8 in the corresponding Source locals. -/
theorem deep_source : ∃ d, Typed.infer (S.at sl) (.ident "se01") = some ⟨u8, d⟩ := by
  obtain ⟨_, _, τ, _, found, d, inferred⟩ := capture_fresh_name_lookup C S sl ec context
    "se01" "se" 1 { funs := [] } 9 {} (binding := .val .uint 8 []) rfl rfl rfl
  have same : u8 = τ := Option.some.inj found
  cases same
  exact ⟨d, inferred⟩
/-- `se1` selects a distinct earlier parsed alias intrinsically, while raw lookup selects bool. -/
theorem distinct_selection :
    NCtx.lookupTy (Var.ofName "se1") ec.toNCtx = some (.val .uint) ∧
    Semantics.lookupBy "se1" ec = some (.val .bool 256 []) ∧
    Var.ofName "se01" = Var.ofName "se1" ∧ "se01" ≠ "se1" := by decide
/-- Source still infers the distinct identifier `se1` as bool. -/
theorem distinct_source : ∃ d, Typed.infer (S.at sl) (.ident "se1") = some ⟨.bool, d⟩ := by
  obtain ⟨τ, _, found, d, inferred⟩ := context.infer_lookup S "se1" (binding := .val .bool 256 []) rfl
  have same : STy.bool = τ := Option.some.inj found
  cases same
  exact ⟨d, inferred⟩
/-- Actual synthesis of `se1` selects the preceding `se01` uint local. -/
theorem aliased_synth : synth C ec.toNCtx (.name "se1") =
    .ok (.val .uint (.simple (.local (.there .here)))) := by
  rw [synth]
  rfl
/-- Guarding imported `se1` forces capture of the actual selected uint, while metadata lookup supplies width256. -/
theorem guarded_capture : captureExpr C (.name "se1")
    { funs := [], mutableFreshNames := ["se1"] } (ec, 2) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 2)
      (some (.simple (.local (.there .here)))))], .name "se2"),
      (("se2", .val .uint 256 []) :: ec, 3)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read]
  simp only [show Var.ofName "se1" = .fresh "se" 1 from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false]
  simp only [show (C.rootType "se1").isSome = false from rfl]
  simp only [
       TExpr.toVal?]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
    List.contains_cons, List.contains_nil, beq_self_eq_true,  List.any_nil,
    Bool.false_or,  Bool.or_false,
      ↓reduceIte, aliased_synth]
  rfl
/-- An inlined range containing index1 also disables `se1` passthrough. -/
theorem inlined_capture : captureExpr C (.name "se1")
    { funs := [], inlined := [(1, 2)] } (ec, 2) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 2)
      (some (.simple (.local (.there .here)))))], .name "se2"),
      (("se2", .val .uint 256 []) :: ec, 3)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read]
  simp only [show Var.ofName "se1" = .fresh "se" 1 from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false]
  simp only [show (C.rootType "se1").isSome = false from rfl]
  simp only [
       TExpr.toVal?]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
     List.contains_nil,  List.any_cons, List.any_nil,
    Bool.false_or,  Bool.or_false, Bool.and_self,
    show decide (1 ≤ 1) = true from rfl, show decide (1 < 2) = true from rfl, ↓reduceIte, aliased_synth]
  rfl
/-- Missing `se01` still takes the unguarded early return in an empty context. -/
theorem missing_kept : captureExpr C (.name "se01") { funs := [] } ([], 9) {} =
    .ok ((([], .name "se01"), ([], 9)), {}) :=
  (capture_fresh_name_missing C [] [] .nil "se01" "se" 1 _ _ _ rfl rfl rfl).1
/-- Source refuses missing `se01` in this concrete empty environment. -/
theorem missing_source_refused : Typed.infer S (.ident "se01") = none := by rfl
/-- Marking missing `se01` mutable forces actual synthesis and its unknown-name refusal. -/
theorem missing_guarded_refused : captureExpr C (.name "se01")
    { funs := [], mutableFreshNames := ["se01"] } ([], 9) {} =
      .error "unknown name se01" := by
  have hs : synth C (ECtx.toNCtx []) (.name "se01") = .error "unknown name se01" := by
    rw [synth]
    rfl
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read]
  simp only [show Var.ofName "se01" = .fresh "se" 1 from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false]
  simp only [show (C.rootType "se01").isSome = false from rfl]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
    List.contains_cons, List.contains_nil, beq_self_eq_true,  List.any_nil,
    Bool.false_or,  Bool.or_false,
      ↓reduceIte, hs]
/-- Exact-string freshness accepts `se1` beside `se01`; it does not assert parsed-name uniqueness. -/
theorem freshness_distinction : checkFresh C [("se01", .val .uint 8 [])] "se1" = .ok () ∧
    checkFresh C [("se1", .val .uint 8 [])] "se1" =
      .error "se1 is already declared, or names a state variable" := ⟨rfl, rfl⟩
/-- Aliased `se1` synthesizes uint while the distinct Source identifier still infers bool. -/
theorem actual_mismatch : (∃ v, synth C ec.toNCtx (.name "se1") = .ok (.val .uint v)) ∧
    (∃ d, Typed.infer (S.at sl) (.ident "se1") = some ⟨.bool, d⟩) :=
  ⟨synth_name_selected_scalar C ec "se1" .uint distinct_selection.1, distinct_source⟩
/-- The selected uint for `se1` must come from a distinct parsed alias, not its bool Source binding. -/
theorem alias_branch : ∃ y : String, y ≠ "se1" ∧ Var.ofName y = Var.ofName "se1" := by
  obtain ⟨_, pre, suffix, y, binding, _, _, typed, result⟩ :=
    selected_scalar_child_classification C S ec sl context "se1" .uint distinct_selection.1
  rcases result with ⟨_, raw, _⟩ | alias
  · have eq := Option.some.inj (raw.symm.trans distinct_selection.2.1)
    subst binding
    cases typed
  · exact ⟨y, alias⟩
/-- Forced `se1` capture allocates the selected uint at `se2`, retaining its actual width and shape. -/
theorem captured_selection :
    ("se2", .val .uint 256 []) :: ec =
      ("se2", .val .uint (widthIn C ec (.name "se1")) (scalarShape C ec (.name "se1"))) :: ec ∧
    checkFresh C ec "se2" = .ok () := by
  obtain ⟨_, result⟩ := capture_name_selected_scalar C ec "se1" .uint distinct_selection.1 guarded_capture
  rcases result with ⟨impossible, _, _⟩ | ⟨v, _, bindings, _, fresh⟩
  · cases impossible
  · exact ⟨bindings, fresh⟩
/-- A name absent from every parsed local has no intrinsic selection. -/
example : ec.toNCtx.lookupTy (Var.ofName "se9") = none :=
  (lookupTy_none_iff "se9" ec).mpr (by decide)
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.FreshName
