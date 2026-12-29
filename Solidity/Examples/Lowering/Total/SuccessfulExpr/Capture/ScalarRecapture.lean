import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarRecapture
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
private def scalarNames : ECtx := [("pad", .val .bool 256 []),
  ("se01", .val .uint 16 []), ("se1", .val .uint 8 [])]
/-- Guarded `se1` retains its own eight-bit width beside the padded uint16. -/
theorem alias_width : widthIn C scalarNames (.name "se1") = 8 :=
  scalar_lookup_width C scalarNames "se1" .uint 8 [] rfl
private def capturedHead (locals : ECtx) :=
  (captureExpr C (.name "se1") { funs := [], mutableFreshNames := ["se1"] }
    (locals, 2) {}).toOption.map (fun run => run.1.2.1.head?)
#guard capturedHead scalarNames == some (some ("se2", .val .uint 8 []))
private def booleanNames : ECtx := [("pad", .val .bool 256 []),
  ("se01", .val .uint 16 []), ("se1", .val .bool 256 [])]
/-- Guarded `se1` selects the Boolean in both intrinsic and raw lookup. -/
theorem boolean_selection :
    NCtx.lookupTy (Var.ofName "se1") booleanNames.toNCtx = some (.val .bool) ∧
    Semantics.lookupBy "se1" booleanNames = some (.val .bool 256 []) := ⟨rfl, rfl⟩
#guard capturedHead booleanNames == some (some ("se2", .val .bool 256 []))

private def capturedScalar (locals : ECtx) (p : PrimTy) (width : Nat)
    (value : Val C locals.toNCtx.ctx p) :
    Except String (((SProg C × RawExpr) × (ECtx × Nat)) × CallMemo) :=
  let decl := SStmt.of locals.toNCtx (.declLocal p (.fresh "se" 2) (some value))
  .ok ((([decl], .name "se2"), (("se2", .val p width []) :: locals, 3)), {})
private def GuardedCapture (locals : ECtx) (p : PrimTy) (width : Nat)
    (value : Val C locals.toNCtx.ctx p) : Prop :=
  captureExpr C (.name "se1") { funs := [], mutableFreshNames := ["se1"] } (locals, 2) {} =
    capturedScalar locals p width value

private theorem guarded_captures :
    GuardedCapture scalarNames .uint 8 (.simple (.local (.there (.there .here)))) ∧
    GuardedCapture booleanNames .bool 256 (.simple (.local (.there (.there .here)))) := by
  constructor
  · exact capture_guarded_scalar_eq C "se1" "se" 1 _ scalarNames 2 {} .uint _
      rfl rfl (by rw [synth]; rfl)
  · exact capture_guarded_scalar_eq C "se1" "se" 1 _ booleanNames 2 {} .bool _
      rfl rfl (by rw [synth]; rfl)

/-- The guarded canonical `uint8 se1` captures the third slot at width eight. -/
theorem canonical_capture :
    GuardedCapture scalarNames .uint 8 (.simple (.local (.there (.there .here)))) :=
  guarded_captures.1

/-- The guarded `bool se1` captures its own Boolean slot. -/
theorem mismatch_capture :
    GuardedCapture booleanNames .bool 256 (.simple (.local (.there (.there .here)))) :=
  guarded_captures.2

/-- Actual `uint8 se1` recapture derives the retained uint8 context. -/
theorem alias_target_context : RetainedContext (("se2", .val .uint 8 []) :: scalarNames)
    [("se2", .int ⟨false, 8, by decide⟩), ("pad", .bool),
      ("se01", .int ⟨false, 16, by decide⟩), ("se1", .int ⟨false, 8, by decide⟩)] := by
  have hctx : RetainedContext scalarNames [("pad", .bool),
      ("se01", .int ⟨false, 16, by decide⟩), ("se1", .int ⟨false, 8, by decide⟩)] :=
    .cons _ (.existing (.scalar (.ofKind .boolean [] rfl)))
      (.cons _ (.existing (.scalar (.ofKind (.integer ⟨false, 16, by decide⟩) [] rfl)))
        (.cons _ (.existing (.scalar (.ofKind (.integer ⟨false, 8, by decide⟩) [] rfl))) .nil))
  obtain ⟨σ, _, _, _, outcome⟩ := capture_scalar_name_conversion C (.integer ⟨false, 8, by decide⟩)
    S scalarNames _ hctx "se1" .uint [] rfl rfl rfl canonical_capture
  rcases outcome with ⟨impossible, _, _⟩ | ⟨v, _, _, _, _, _, result⟩
  · cases impossible
  · rcases result with bad | ⟨_, retained, _⟩
    · exact (bad rfl).elim
    · exact retained
/-- The actual Boolean capture derives the aligned branch and retains its own Source declaration. -/
theorem boolean_target_context : RetainedContext (("se2", .val .bool 256 []) :: booleanNames)
    [("se2", .bool), ("pad", .bool),
      ("se01", .int ⟨false, 16, by decide⟩), ("se1", .bool)] := by
  have hctx : RetainedContext booleanNames [("pad", .bool),
      ("se01", .int ⟨false, 16, by decide⟩), ("se1", .bool)] :=
    .cons _ (.existing (.scalar (.ofKind .boolean [] rfl)))
      (.cons _ (.existing (.scalar (.ofKind (.integer ⟨false, 16, by decide⟩) [] rfl)))
        (.cons _ (.existing (.scalar (.ofKind .boolean [] rfl))) .nil))
  obtain ⟨σ, _, _, _, outcome⟩ := capture_scalar_name_conversion C .boolean S booleanNames _ hctx
    "se1" .bool [] rfl rfl rfl mismatch_capture
  rcases outcome with ⟨impossible, _, _⟩ | ⟨v, _, _, _, _, _, result⟩
  · cases impossible
  · rcases result with bad | ⟨_, retained, _⟩
    · exact (bad rfl).elim
    · exact retained
/-- The two fixture types have distinct intrinsic primitives. -/
theorem mismatch_branch : PrimTy.uint ≠ ScalarKind.boolean.prim := by decide
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarRecapture
