import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Deep address recapture preserves first-match metadata and actual Source conversion refusal. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarRecapture
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("#address", 20), ("#address", 19), ("unused", 7)]
private def ec : ECtx := [("pad", .val .bool 256 []), ("a", .val .uint 256 rows)]
private def source (payable : Bool) : List (String × STy) := [("pad", .bool), ("a", .address payable)]
private def outRows : List (String × Nat) := ("#address", 20) :: rows
private def captured : ECtx := ("se1", .val .uint 256 outRows) :: ec
/-- `bool pad; address a;` synthesizes `a` from the actual second intrinsic slot. -/
private theorem selected : synth C ec.toNCtx (.name "a") =
    .ok (.val .uint (.simple (.local (.there .here)))) := by rw [synth]; rfl
/-- `address se1 = a` captures the deep address and copies every original metadata row. -/
theorem actual_capture : captureExpr C (.name "a") { funs := [] } (ec, 1) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.simple (.local (.there .here)))))], .name "se1"), (captured, 2)), {}) := by
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift]
  simp only [show Var.ofName "a" = .user "a" from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false, pure_bind]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure, selected, TExpr.toVal?]
  rfl
/-- `address a` preserves all selected observations even with a conflicting later address row. -/
theorem observations :
    rowObservation (("", 256) :: scalarShape C ec (.name "a")) "" =
      rowObservation (("", 256) :: rows) "" :=
  scalar_lookup_observation C ec "a" .uint 256 rows rfl
/-- Both `address a` and `address payable a` admit the actual retained address metadata. -/
private theorem context (payable : Bool) : RetainedContext ec (source payable) := by
  have ht : (ScalarKind.address payable).ty = .address payable := by cases payable <;> rfl
  refine .cons _ (.existing (.scalar (.ofKind .boolean [] rfl))) (.cons _ ?_ .nil)
  exact ht ▸ RetainedBinding.existing (.scalar (.ofKind (.address payable) rows rfl))
/-- `address se1 = a` retains actual Source child inference, output context and conversion outcome. -/
theorem conversion (payable target : Bool) :
    (∃ d, Typed.infer (S.at (source payable)) (.ident "a") = some ⟨.address payable, d⟩) ∧
    RetainedContext captured (("se1", .address target) :: source payable) ∧
    (((STy.address payable).implicit S.isBase S.mapFree (.address target) = false ∧
      StmtD.inferSimple S (k := .body) (source payable)
        (.declVar (.varDecl (.elem (ScalarKind.address target).elem) none "se1") (.some (.ident "a"))) = none) ∨
     ((STy.address payable).implicit S.isBase S.mapFree (.address target) = true ∧
      ∃ d, StmtD.inferSimple S (k := .body) (source payable)
        (.declVar (.varDecl (.elem (ScalarKind.address target).elem) none "se1") (.some (.ident "a"))) =
          some ⟨("se1", .address target) :: source payable, d⟩)) := by
  obtain ⟨σ, raw, child, _, outcome⟩ := capture_scalar_name_conversion C (.address target) S
    ec (source payable) (context payable) "a" .uint rows rfl rfl rfl actual_capture
  have same : STy.address payable = σ := Option.some.inj raw
  cases same
  rcases outcome with ⟨impossible, _, _⟩ | ⟨v, _, _, _, _, _, result⟩
  · cases impossible
  · rcases result with bad | ⟨_, retained, guards, _⟩
    · exact (bad rfl).elim
    · have ht : (ScalarKind.address target).ty = .address target := by cases target <;> rfl
      rw [ht] at retained guards
      exact ⟨child, retained, guards⟩
/-- Source accepts `address se1 = a` when `a` is declared `address payable`. -/
theorem payable_to_address : ∃ d, StmtD.inferSimple S (k := .body) (source true)
    (.declVar (.varDecl (.elem .address) none "se1") (.some (.ident "a"))) =
      some ⟨("se1", .address false) :: source true, d⟩ := by
  rcases (conversion true false).2.2 with ⟨bad, _⟩ | ⟨_, d, inferred⟩
  · cases bad
  · exact ⟨d, inferred⟩
/-- Source refuses `address payable se1 = a` when `a` is declared nonpayable `address`. -/
theorem address_to_payable_refused : StmtD.inferSimple S (k := .body) (source false)
    (.declVar (.varDecl (.elem .addressPayable) none "se1") (.some (.ident "a"))) = none := by
  rcases (conversion false true).2.2 with ⟨_, refused⟩ | ⟨bad, _⟩
  · exact refused
  · cases bad
private def aliases : ECtx := [("pad", .val .bool 256 []),
  ("se01", .val .uint 16 []), ("se1", .val .uint 8 [])]
/-- Guarded `se1` reads the earlier parsed uint alias while retaining the raw eight-bit width. -/
theorem alias_width : widthIn C aliases (.name "se1") = 8 :=
  scalar_lookup_width C aliases "se1" .uint 8 [] rfl
#guard (captureExpr C (.name "se1") { funs := [], mutableFreshNames := ["se1"] } (aliases, 2) {}).toOption.map
  (fun z => z.1.2.1.head?) == some (some ("se2", .val .uint 8 []))
private def mismatch : ECtx := [("pad", .val .bool 256 []),
  ("se01", .val .uint 16 []), ("se1", .val .bool 256 [])]
/-- Guarded `se1` may synthesize uint while raw lookup selects bool; the mismatch remains explicit. -/
theorem mismatch_selection :
    NCtx.lookupTy (Var.ofName "se1") mismatch.toNCtx = some (.val .uint) ∧
    Semantics.lookupBy "se1" mismatch = some (.val .bool 256 []) := ⟨rfl, rfl⟩
#guard (captureExpr C (.name "se1") { funs := [], mutableFreshNames := ["se1"] } (mismatch, 2) {}).toOption.map
  (fun z => z.1.2.1.head?) == some (some ("se2", .val .uint 256 []))
/-- The guarded alias case `uint8 se1` really captures the earlier uint16 slot with raw width8. -/
theorem alias_capture : captureExpr C (.name "se1")
    { funs := [], mutableFreshNames := ["se1"] } (aliases, 2) {} =
    .ok ((([.of aliases.toNCtx (.declLocal .uint (.fresh "se" 2)
      (some (.simple (.local (.there .here)))))], .name "se2"),
      (("se2", .val .uint 8 []) :: aliases, 3)), {}) := by
  have hs : synth C aliases.toNCtx (.name "se1") =
      .ok (.val .uint (.simple (.local (.there .here)))) := by rw [synth]; rfl
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read]
  simp only [show Var.ofName "se1" = .fresh "se" 1 from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false, show (C.rootType "se1").isSome = false from rfl]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
    List.contains_cons, List.contains_nil, beq_self_eq_true, List.any_nil,
    Bool.false_or, Bool.or_false, ↓reduceIte, hs, TExpr.toVal?]
  rfl
/-- The guarded `bool se1` mismatch really captures the parsed uint slot without changing its primitive. -/
theorem mismatch_capture : captureExpr C (.name "se1")
    { funs := [], mutableFreshNames := ["se1"] } (mismatch, 2) {} =
    .ok ((([.of mismatch.toNCtx (.declLocal .uint (.fresh "se" 2)
      (some (.simple (.local (.there .here)))))], .name "se2"),
      (("se2", .val .uint 256 []) :: mismatch, 3)), {}) := by
  have hs : synth C mismatch.toNCtx (.name "se1") =
      .ok (.val .uint (.simple (.local (.there .here)))) := by rw [synth]; rfl
  simp only [captureExpr, synthM, nctx, ctx, bind, get, getThe, MonadStateOf.get,
    pure, liftM, monadLift, MonadLift.monadLift, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read]
  simp only [show Var.ofName "se1" = .fresh "se" 1 from rfl, RawExpr.isLit,
    Bool.false_or, Bool.false_eq_true, if_false, show (C.rootType "se1").isSome = false from rfl]
  simp only [bind, pure, ReaderT.bind, StateT.bind, ReaderT.pure, StateT.pure,
    StateT.get, ElabM.lift, StateT.lift, Except.bind, Except.pure,
    List.contains_cons, List.contains_nil, beq_self_eq_true, List.any_nil,
    Bool.false_or, Bool.or_false, ↓reduceIte, hs, TExpr.toVal?]
  rfl
/-- Actual `uint8 se1` alias recapture derives target context; it asserts no equality of runtime values. -/
theorem alias_target_context : RetainedContext (("se2", .val .uint 8 []) :: aliases)
    [("se2", .int ⟨false, 8, by decide⟩), ("pad", .bool),
      ("se01", .int ⟨false, 16, by decide⟩), ("se1", .int ⟨false, 8, by decide⟩)] := by
  have hctx : RetainedContext aliases [("pad", .bool),
      ("se01", .int ⟨false, 16, by decide⟩), ("se1", .int ⟨false, 8, by decide⟩)] :=
    .cons _ (.existing (.scalar (.ofKind .boolean [] rfl)))
      (.cons _ (.existing (.scalar (.ofKind (.integer ⟨false, 16, by decide⟩) [] rfl)))
        (.cons _ (.existing (.scalar (.ofKind (.integer ⟨false, 8, by decide⟩) [] rfl))) .nil))
  obtain ⟨σ, _, _, _, outcome⟩ := capture_scalar_name_conversion C (.integer ⟨false, 8, by decide⟩)
    S aliases _ hctx "se1" .uint [] rfl rfl rfl alias_capture
  rcases outcome with ⟨impossible, _, _⟩ | ⟨v, _, _, _, _, _, result⟩
  · cases impossible
  · rcases result with bad | ⟨_, retained, _⟩
    · exact (bad rfl).elim
    · exact retained
/-- Actual `bool se1` alias recapture takes the classifier's primitive-mismatch branch. -/
theorem mismatch_branch : PrimTy.uint ≠ ScalarKind.boolean.prim := by
  have hctx : RetainedContext mismatch [("pad", .bool),
      ("se01", .int ⟨false, 16, by decide⟩), ("se1", .bool)] :=
    .cons _ (.existing (.scalar (.ofKind .boolean [] rfl)))
      (.cons _ (.existing (.scalar (.ofKind (.integer ⟨false, 16, by decide⟩) [] rfl)))
        (.cons _ (.existing (.scalar (.ofKind .boolean [] rfl))) .nil))
  obtain ⟨σ, _, _, _, outcome⟩ := capture_scalar_name_conversion C .boolean S mismatch _ hctx
    "se1" .uint [] rfl rfl rfl mismatch_capture
  rcases outcome with ⟨impossible, _, _⟩ | ⟨v, _, _, _, _, _, result⟩
  · cases impossible
  · rcases result with bad | ⟨impossible, _⟩
    · exact bad
    · cases impossible
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarRecapture
