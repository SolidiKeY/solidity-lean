import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Non-head scalar conversion, first-match shadowing and admitted parsed-name aliases. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarLookup
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("#address", 20)]
private def suffix : ECtx := [("a", .val .bool 256 [])]
private def ec : ECtx := ("pad", .val .bool 256 []) :: ("a", .val .uint 256 rows) :: suffix
private def source (payable : Bool) : List (String × STy) :=
  [("pad", .bool), ("a", .address payable), ("a", .bool)]
private def captured : ECtx := ("se1", .val .uint 256 (("#address", 20) :: rows)) :: ec
private theorem context (payable : Bool) : Context ec (source payable) := by
  have ht : (ScalarKind.address payable).ty = .address payable := by cases payable <;> rfl
  refine .cons _ (.scalar (.ofKind .boolean [] rfl)) (.cons _ ?_
    (.cons _ (.scalar (.ofKind .boolean [] rfl)) .nil))
  exact ht ▸ Binding.scalar (.ofKind (.address payable) rows rfl)
/-- The non-head address keeps its raw rows and has no reference width path. -/
theorem raw_metadata : widthPath? C ec (.name "a") = none ∧ localShape ec "a" = rows :=
  scalar_lookup_metadata C ec "a" .uint 256 rows rfl
/-- The mixed context derives actual Source child inference for the nearer address. -/
theorem nonhead_child (payable : Bool) :
    ∃ d, Typed.infer (S.at (source payable)) (.ident "a") = some ⟨.address payable, d⟩ := by
  obtain ⟨_, _, _, σ, _, found, child⟩ := scalar_lookup_child C S ec (source payable)
    (context payable) "a" (.address payable) rows rfl rfl rfl
  have eq : STy.address payable = σ := Option.some.inj found
  cases eq
  exact child
/-- `bool pad; address a;` reads the nearer `a`, not the older shadowed bool. -/
theorem selected : synth C ec.toNCtx (.name "a") =
    .ok (.val .uint (.simple (.local (.there .here)))) := by rw [synth]; rfl
/-- Actual non-head capture copies the selected address marker, including its duplicate. -/
theorem actual_capture : captureExpr C (.name "a") { funs := [] } (ec, 1) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.simple (.local (.there .here)))))], .name "se1"), (captured, 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [show Var.ofName "a" = .user "a" from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, selected, TExpr.toVal?]
  rfl
/-- Conversion uses the nearer Source address and preserves both success and refusal. -/
theorem conversion (payable target : Bool) :
    ScalarLookupConversion C (.address target) S (source payable) "a" (.address payable)
      ec 1 ([.of ec.toNCtx (.declLocal .uint (.fresh "se" 1)
        (some (.simple (.local (.there .here)))))], .name "se1") captured 2 {} {} := by
  obtain ⟨σ, _, found, result⟩ := capture_scalar_lookup_conversion C (.address target) S
    (source payable) Solidity.Correctness.Lowering.Total.Decode.tables1 [] "a" rows [("pad", .val .bool 256 [])] suffix
    (context payable) (by
      intro entry member
      simp only [List.mem_singleton] at member
      subst entry
      decide) rfl { funs := [] } 1 {} _ captured 2 {} actual_capture
  have eq : STy.address payable = σ := Option.some.inj found
  cases eq
  exact result
/-- `address se1 = a` succeeds for the non-head `address payable a`. -/
theorem payable_to_address : ∃ d, StmtD.inferSimple S (k := .body) (source true)
    (.declVar (.varDecl (.elem .address) none "se1") (.some (.ident "a"))) =
      some ⟨("se1", .address false) :: source true, d⟩ := by
  rcases (conversion true false).2.2.2 with ⟨bad, _⟩ |
    ⟨y, output, _, _, _, guards, _⟩
  · cases bad
  · have spelling : toString y = "se1" := RawExpr.name.inj output.symm
    rcases guards with ⟨_, success⟩ | ⟨bad, _⟩
    · exact spelling ▸ success
    · cases bad
/-- `address payable se1 = a` refuses the non-head nonpayable address. -/
theorem address_to_payable_refused : StmtD.inferSimple S (k := .body) (source false)
    (.declVar (.varDecl (.elem .addressPayable) none "se1") (.some (.ident "a"))) = none := by
  rcases (conversion false true).2.2.2 with ⟨bad, _⟩ |
    ⟨y, output, _, _, _, guards, _⟩
  · cases bad
  · have spelling : toString y = "se1" := RawExpr.name.inj output.symm
    rcases guards with ⟨bad, _⟩ | ⟨_, refused⟩
    · cases bad
    · exact spelling ▸ refused
/-- `int16 n` retains signed synthesis and width beyond a bool prefix. -/
theorem signed_width_control :
    synth C (ECtx.toNCtx [("pad", .val .bool 256 []), ("n", .val .int 16 [])]) (.name "n") =
      .ok (.val .int (.simple (.local (.there .here)))) ∧
    widthIn C [("pad", .val .bool 256 []), ("n", .val .int 16 [])] (.name "n") = 16 := by
  constructor
  · rw [synth]; rfl
  · rfl
/-- `bytes4 b` uses uint synthesis and its exact width and byte marker at non-head depth. -/
theorem bytes_width_control :
    synth C (ECtx.toNCtx [("pad", .val .bool 256 []), ("b", .val .uint 32 [("#bytes", 4)])])
      (.name "b") = .ok (.val .uint (.simple (.local (.there .here)))) ∧
    widthIn C [("pad", .val .bool 256 []), ("b", .val .uint 32 [("#bytes", 4)])] (.name "b") = 32 ∧
    bytesOf? C [("pad", .val .bool 256 []), ("b", .val .uint 32 [("#bytes", 4)])] (.name "b") = some 4 := by
  refine ⟨?_, rfl, rfl⟩
  rw [synth]; rfl
private def aliases : ECtx :=
  [("pad", .val .bool 256 []), ("se01", .val .uint 16 []), ("se1", .val .bool 256 [])]
/-- Admitted `se01:uint16` aliases `se1:bool` intrinsically but not in raw metadata lookup. -/
theorem alias_counterexample :
    Var.ofName "se01" = Var.ofName "se1" ∧
    Semantics.lookupBy "se1" aliases = some (.val .bool 256 []) ∧
    aliases.toNCtx.lookupTy (Var.ofName "se1") = some (.val .uint) ∧
    synth C aliases.toNCtx (.name "se1") =
      .ok (.val .uint (.simple (.local (.there .here)))) ∧
    widthIn C aliases (.name "se1") = 256 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  rw [synth]; rfl
/-- The same admitted alias context infers raw `se1` as bool on the Source side. -/
theorem alias_source : ∃ d, Typed.infer
    (S.at [("pad", .bool), ("se01", .int ⟨false, 16, by decide⟩), ("se1", .bool)])
    (.ident "se1") = some ⟨.bool, d⟩ := by
  have hc : Context aliases
      [("pad", .bool), ("se01", .int ⟨false, 16, by decide⟩), ("se1", .bool)] :=
    .cons _ (.scalar (.ofKind .boolean [] rfl))
      (.cons _ (.scalar (.ofKind (.integer ⟨false, 16, by decide⟩) [] rfl))
        (.cons _ (.scalar (.ofKind .boolean [] rfl)) .nil))
  obtain ⟨τ, _, found, child⟩ := hc.infer_lookup S "se1" (binding := .val .bool 256 []) rfl
  have eq : STy.bool = τ := Option.some.inj found
  cases eq
  exact child
private def alignedAliases : ECtx :=
  [("se01", .val .uint 16 []), ("se1", .val .uint 8 [])]
private def alignedSource : List (String × STy) :=
  [("se01", .int ⟨false, 16, by decide⟩), ("se1", .int ⟨false, 8, by decide⟩)]
/-- The guarded raw uint8 name captures the earlier normalized uint16 slot with width 8. -/
theorem aligned_alias_capture : captureExpr C (.name "se1")
    { funs := [], mutableFreshNames := ["se1"] } (alignedAliases, 2) {} =
    .ok ((([.of alignedAliases.toNCtx (.declLocal .uint (.fresh "se" 2)
      (some (.simple (.local .here))))], .name "se2"),
      (("se2", .val .uint 8 []) :: alignedAliases, 3)), {}) := by
  have hs : synth C alignedAliases.toNCtx (.name "se1") =
      .ok (.val .uint (.simple (.local .here))) := by rw [synth]; rfl
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read]
  simp only [show Var.ofName "se1" = .fresh "se" 1 from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false, show (C.rootType "se1").isSome = false from rfl]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
    List.contains_cons, List.contains_nil, beq_self_eq_true, List.any_nil,
    Bool.or_false, ↓reduceIte, hs, TExpr.toVal?]
  rfl
/-- Equal primitives permit conversion typing even when normalized and raw slots differ. -/
theorem aligned_alias_conversion :
    ScalarLookupConversion C (.integer ⟨false, 8, by decide⟩) S alignedSource "se1"
      (.int ⟨false, 8, by decide⟩) alignedAliases 2
      ([.of alignedAliases.toNCtx (.declLocal .uint (.fresh "se" 2)
        (some (.simple (.local .here))))], .name "se2")
      (("se2", .val .uint 8 []) :: alignedAliases) 3 {} {} := by
  have hc : Context alignedAliases alignedSource :=
    .cons _ (.scalar (.ofKind (.integer ⟨false, 16, by decide⟩) [] rfl))
      (.cons _ (.scalar (.ofKind (.integer ⟨false, 8, by decide⟩) [] rfl)) .nil)
  obtain ⟨σ, _, found, result⟩ := capture_scalar_raw_lookup_conversion C
    (.integer ⟨false, 8, by decide⟩) S alignedSource
    Solidity.Correctness.Lowering.Total.Decode.tables1 [] alignedAliases "se1" []
    hc rfl rfl rfl _ 2 {} _ _ 3 {} aligned_alias_capture
  have eq : STy.int ⟨false, 8, by decide⟩ = σ := Option.some.inj found
  cases eq
  exact result
/-- The conversion result derives the actual uint8 initializer success from raw Source lookup. -/
theorem aligned_alias_initializer : ∃ d, StmtD.inferSimple S (k := .body) alignedSource
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se2") (.some (.ident "se1"))) =
      some ⟨("se2", .int ⟨false, 8, by decide⟩) :: alignedSource, d⟩ := by
  rcases aligned_alias_conversion.2.2.2 with ⟨bad, _⟩ |
    ⟨y, output, _, _, _, guards, _⟩
  · cases bad
  · have spelling : toString y = "se2" := RawExpr.name.inj output.symm
    rcases guards with ⟨_, success⟩ | ⟨bad, _⟩
    · exact spelling ▸ success
    · cases bad
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarLookup
