import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist

/-! These callback probes isolate the production assignment entry body. They
are not end-to-end proofs of source assignment validity: the ordinary target
is deliberately a literal, while the callback verifies the reached write. -/
namespace Solidity.Examples.ElabTotal.HoistAssignmentEntry

open Solidity Semantics ElabAgree

attribute [local irreducible] hoistWith

private def C : Contract := {vars := []}
private def R : RefTy := .mapping .uint .uint
private def locals : ECtx := [("dst", .alias R), ("source", .alias R)]
private def sc : ElabScope := {funs := []}
private def fetch : RawExpr := .call "fetch" []

/-- The RHS records its visit before the write; the write accepts only the
actual singleton and state expected after the selected production capture. -/
private def probe (alias : Bool) (value : String) (counter size : Nat) : DecodeKnot C :=
  fun entry => match entry with
  | .hoist (.call "fetch" []) => do
    modify fun (Γ, n) => (Γ, n + 3)
    modifyThe CallMemo fun m => {m with starts := ("rhs", 1) :: m.starts}
    pure ([], .name "source")
  | .stmt (.assign l (.name r)) => do
    let (Γ, n) ← get
    let m ← getThe CallMemo
    if (match l with | .num 0 => !alias | .name "dst" => alias | _ => false) && r == value && n == counter && Γ.length == size &&
        m.starts == [("rhs", 1)] then
      modify fun (Γ, n) => (Γ, n + 5)
      modifyThe CallMemo fun m => {m with starts := ("write", 1) :: m.starts}
      pure []
    else throw "wrong assignment continuation"
  | _ => throw "unexpected callback"

private theorem assignment (rc : ElabRec C) (l r : RawExpr) :
    hoistWith C rc (.assign l r) = (do
      let rhs ← rc.hoist r
      let ec ← ctx
      let captured ← if storageMappingAlias? C ec l then forceArg C rhs.2
        else captureExpr C rhs.2
      let written ← rc.elabStmtsP [.assign l captured.2]
      pure (rhs.1 ++ captured.1 ++ written, captured.2)) := by
  have fold : (liftM (RawExpr.assign l r).foldConst : ElabM RawExpr) =
      pure (.assign l r) := rfl
  unfold hoistWith
  extract_lets
  rw [fold]
  simp -zeta only [pure_bind, bind_assoc]
  rfl

private theorem fetch_run (k : DecodeKnot C) :
    (callBodyRec C k).hoist fetch = k (.hoist fetch) := by
  change hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
    (fun f args res w targets ctor resNew selfFrame =>
      k (.callRet f args res w targets ctor resNew selfFrame)) fetch = _
  simp only [fetch, hoistWithCallbacks, ElabHoist.namedStructural_call]

private theorem stmts (k : DecodeKnot C) (ss : List RawStmt) :
    (callBodyRec C k).elabStmtsP ss = elabStmtsPWith C (fun s => k (.stmt s)) ss := rfl

private theorem source_name : Var.ofName "source" = .user "source" := rfl

private theorem source_synth : synth C locals.toNCtx (.name "source") =
    .ok (.path (.ref R) (.alias (.there .here))) := by
  rw [synth]
  rfl

private theorem target_synth : synth C locals.toNCtx (.name "dst") =
    .ok (.path (.ref R) (.alias .here)) := by
  rw [synth]
  rfl

private theorem literal_synth (Γ : NCtx) : synth C Γ (.num 0) =
    .ok (.val .uint (.simple (.lit 0 (by decide)))) := by
  rw [synth]
  rfl

/-- Ordinary capture retains a named reference. RHS and singleton write run
in order, preserving the complete local context and both memo entries. -/
example : knotF C (probe false "source" 6 2)
    (.hoist (.assign (.num 0) fetch)) sc (locals, 3) {} =
      .ok ((([], .name "source"), (locals, 11)),
        {starts := [("write", 1), ("rhs", 1)]}) := by
  change hoistWith C (callBodyRec C _) _ _ _ _ = _
  rw [assignment, fetch_run]
  simp [probe, fetch, stmts, elabStmtsPWith, RawExpr.isLit, RawExpr.bytesLit?, source_name, R, storageMappingAlias?, captureExpr, synthM, nctx, ctx,
    source_synth, literal_synth, bind, pure, ReaderT.bind, StateT.bind, Except.bind,
    ReaderT.pure, StateT.pure, Except.pure, modify, modifyThe, modifyGet, set, get, getThe,
    MonadStateOf.get, MonadStateOf.modifyGet, StateT.get, StateT.modifyGet, StateT.set,
    ElabM.lift, StateT.lift, monadLift, MonadLift.monadLift, liftM]
  all_goals rfl

/-- A mapping alias target forces a snapshot of the named RHS. The write
requires the fresh reference, its new local and the post-capture counter. -/
example : knotF C (probe true "sp6" 7 3)
    (.hoist (.assign (.name "dst") fetch)) sc (locals, 3) {} =
      .ok ((([.of locals.toNCtx (.declStorage R (.fresh "sp" 6)
        (some (.path (.alias (.there .here)))))], .name "sp6"),
        (("sp6", .alias R) :: locals, 12)),
        {starts := [("write", 1), ("rhs", 1)]}) := by
  change hoistWith C (callBodyRec C _) _ _ _ _ = _
  rw [assignment, fetch_run]
  simp [probe, fetch, stmts, elabStmtsPWith, RawExpr.isLit, RawExpr.bytesLit?, source_name, R, storageMappingAlias?, forceArg, synthM, nctx, ctx,
    source_synth, target_synth, captureRef, captureAs, freshCapture, declare,
    bind, pure, ReaderT.bind, StateT.bind, Except.bind,
    ReaderT.pure, StateT.pure, Except.pure, modify, modifyThe, modifyGet, set, get, getThe,
    MonadStateOf.get, MonadStateOf.modifyGet, StateT.get, StateT.modifyGet, StateT.set,
    ElabM.lift, StateT.lift, monadLift, MonadLift.monadLift, liftM]
  rfl

/-- Refusal in the singleton callback is propagated after successful RHS
and ordinary capture, rather than replaced by an assignment result. -/
example : knotF C (probe false "wrong" 6 2)
    (.hoist (.assign (.num 0) fetch)) sc (locals, 3) {} =
      .error "wrong assignment continuation" := by
  change hoistWith C (callBodyRec C _) _ _ _ _ = _
  rw [assignment, fetch_run]
  simp [probe, fetch, stmts, elabStmtsPWith, RawExpr.isLit, RawExpr.bytesLit?, source_name, R, storageMappingAlias?, captureExpr, synthM, nctx, ctx,
    source_synth, literal_synth, bind, pure, ReaderT.bind, StateT.bind, Except.bind,
    ReaderT.pure, StateT.pure, Except.pure, modify, modifyThe, modifyGet, set, get, getThe,
    MonadStateOf.get, MonadStateOf.modifyGet, StateT.get, StateT.modifyGet, StateT.set,
    ElabM.lift, StateT.lift, monadLift, MonadLift.monadLift, liftM]
  all_goals rfl

/-- The production capture refuses an undeclared RHS name before the
singleton write can run. This is a synthesis error, not a probe refusal. -/
example : knotF C (probe false "source" 6 2)
    (.hoist (.assign (.num 0) fetch)) sc ([], 3) {} =
      .error "unknown name source" := by
  have missing : synth C (ECtx.toNCtx []) (.name "source") = .error "unknown name source" := by
    rw [synth]
    rfl
  change hoistWith C (callBodyRec C _) _ _ _ _ = _
  rw [assignment, fetch_run]
  simp [probe, fetch, stmts, elabStmtsPWith, RawExpr.isLit, RawExpr.bytesLit?, source_name,
    R, storageMappingAlias?, captureExpr, synthM, nctx, ctx, missing, literal_synth,
    bind, pure, ReaderT.bind, StateT.bind, Except.bind,
    ReaderT.pure, StateT.pure, Except.pure, modify, modifyThe, modifyGet, set, get, getThe,
    MonadStateOf.get, MonadStateOf.modifyGet, StateT.get, StateT.modifyGet, StateT.set,
    ElabM.lift, StateT.lift, monadLift, MonadLift.monadLift, liftM]

/-- The ordinary fixture consumes the scope-wide congruence export using
only reached RHS and capture-selected singleton decreases. -/
example (μ : ElabV2.Call → ElabScope → Nat)
    (rhsBelow : ∀ st memo site,
      DecodeReached (probe false "source" 6 2)
        (fun K => (callBodyRec C K).hoist fetch) sc st memo site →
      μ site.entry site.scope < μ (.hoist (.assign (.num 0) fetch)) sc)
    (writeBelow : ∀ rhs ec captured,
      Out sc ((callBodyRec C (probe false "source" 6 2)).hoist fetch) rhs →
      Out sc ctx ec →
      Out sc (if storageMappingAlias? C ec (.num 0) then forceArg C rhs.2
        else captureExpr C rhs.2) captured →
      μ (.stmt (.assign (.num 0) captured.2)) sc < μ (.hoist (.assign (.num 0) fetch)) sc) :
    Agree sc (knotF C (probe false "source" 6 2) (.hoist (.assign (.num 0) fetch)))
      (knotF C (ElabV2.cut μ (μ (.hoist (.assign (.num 0) fetch)) sc)
        (probe false "source" 6 2)) (.hoist (.assign (.num 0) fetch))) :=
  ElabAgree.HoistAssignmentEntry.knotF_assign_cut_agree C μ
    (probe false "source" 6 2) sc (.num 0) fetch rhsBelow writeBelow

/-- The alias fixture consumes the run export at its tested entry state.
The write decrease is tied to the successful RHS and selected capture, with
all intermediate contexts, counters and memo states kept in the premise. -/
example (μ : ElabV2.Call → ElabScope → Nat)
    (rhsBelow : ∀ site,
      DecodeReached (probe true "sp6" 7 3)
        (fun K => (callBodyRec C K).hoist fetch) sc (locals, 3) {} site →
      μ site.entry site.scope < μ (.hoist (.assign (.name "dst") fetch)) sc)
    (writeBelow : ∀ rhs st₁ memo₁ ec st₂ memo₂ captured st₃ memo₃,
      (callBodyRec C (probe true "sp6" 7 3)).hoist fetch sc (locals, 3) {} =
        .ok ((rhs, st₁), memo₁) →
      ctx sc st₁ memo₁ = .ok ((ec, st₂), memo₂) →
      (if storageMappingAlias? C ec (.name "dst") then forceArg C rhs.2
        else captureExpr C rhs.2) sc st₂ memo₂ = .ok ((captured, st₃), memo₃) →
      μ (.stmt (.assign (.name "dst") captured.2)) sc <
        μ (.hoist (.assign (.name "dst") fetch)) sc) :
    knotF C (ElabV2.cut μ (μ (.hoist (.assign (.name "dst") fetch)) sc)
      (probe true "sp6" 7 3)) (.hoist (.assign (.name "dst") fetch)) sc (locals, 3) {} =
      knotF C (probe true "sp6" 7 3) (.hoist (.assign (.name "dst") fetch)) sc (locals, 3) {} :=
  ElabAgree.HoistAssignmentEntry.knotF_assign_cut_run C μ
    (probe true "sp6" 7 3) sc (locals, 3) {} (.name "dst") fetch rhsBelow writeBelow

/-- The selected assignment helper keeps the existing statement-height
contract; no concrete rank or universal decrease is constructed here. -/
example (H : RawExpr → ElabM (SProg C × RawExpr))
    (primitive : ∀ e, ElabControlProof.Obs (H e)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height e))
    (top : ElabControlProof.Obs (hoistTopWith C H fetch)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height fetch)) :
    ElabControlProof.Obs (hoistAssignWith C H (.name "dst") fetch)
      (fun out => ElabV2.stmtHeight out.2 ≤
        ElabV2.stmtHeight (.assign (.name "dst") fetch)) :=
  ElabCallHeight.hoistAssignWith_output_height C H _ _ primitive top

end Solidity.Examples.ElabTotal.HoistAssignmentEntry
