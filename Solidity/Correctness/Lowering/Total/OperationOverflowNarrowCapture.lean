import Solidity.Correctness.Panic.Capture
import Solidity.Source.Types

/-! Signed narrowing uses the actual capture and checks its innermost local. -/
namespace Solidity.Correctness.Panic

open Solidity Semantics Checked

variable {C : Contract} {Γ : Ctx}

private theorem signedNarrowLowerFits (width : Nat) (narrow : width < 256) :
    PrimTy.int.inRange (-((2 ^ (width - 1) : Nat) : Int)) = true := by
  apply decide_eq_true
  have interval (m cap : Int) (le : m ≤ cap) (nonneg : 0 ≤ m) (positive : 0 < cap) :
      -cap ≤ -m ∧ -m < cap := by omega
  exact interval _ _ (Int.ofNat_le.mpr (Source.two_pow_le (by omega))) (Int.natCast_nonneg _)
    (Int.natCast_pos.mpr (Source.two_pow_pos 255))

private theorem signedNarrowUpperFits (width : Nat) (narrow : width < 256) :
    PrimTy.int.inRange ((2 ^ (width - 1) - 1 : Nat) : Int) = true := by
  rw [PrimTy.inRange, decide_eq_true_eq]
  have interval (x cap : Int) (nonneg : 0 ≤ x) (capNonneg : 0 ≤ cap) (small : x < cap) :
      -cap ≤ x ∧ x < cap := by omega
  have smaller := Nat.sub_lt (Source.two_pow_pos (width - 1)) (by decide : 0 < 1)
  have cap := Source.two_pow_le (a := width - 1) (b := 255) (by omega)
  have below := Nat.lt_of_lt_of_le smaller cap
  have included := interval _ _ (Int.natCast_nonneg (2 ^ (width - 1) - 1))
    (Int.natCast_nonneg (2 ^ 255)) (Int.ofNat_lt.mpr below)
  exact included

/-- The lower-bound test precedes the upper-bound test of the captured local. -/
def signedCapturedRange (width : Nat) (narrow : width < 256) : Val C (.val .int :: Γ) .bool :=
  andB
    (cmpI .le rfl rfl (litI (-((2 ^ (width - 1) : Nat) : Int)) (signedNarrowLowerFits width narrow))
      (.simple (.local Idx.here)))
    (cmpI .le rfl rfl (.simple (.local Idx.here))
      (litI ((2 ^ (width - 1) - 1 : Nat) : Int) (signedNarrowUpperFits width narrow)))

/-- `narrowCheck` chooses its emitted statement from the actual scope. -/
def capturedNarrowGuard (scope : ElabScope) (condition : Val C Γ .bool) : Stmt C Γ Γ :=
  let data := scope.selfFrame || scope.retainFailureData
  match scope.overflow with
  | some mode => mode.guardStmt condition data
  | none => if data then panicStmt Panic.Site.arithmetic.code condition else .require condition

section Elaborated
variable [FreshNames]

/-- A signed narrow capture emits one declaration, followed by the mode-specific
check of the local introduced by that declaration. -/
theorem narrowCapture_int_linked (e : RawExpr) (width : Nat) (scope : ElabScope) (Γe : ECtx)
    (k : Nat) (value : Val C (ECtx.toNCtx Γe).ctx .int)
    (operation : checkedNarrow? C Γe e = some (.int, width)) (narrow : width < 256)
    (operand : check C (ECtx.toNCtx Γe) .int e = .ok value)
    (fresh : checkFresh C Γe (toString (Var.fresh "se" k)) = .ok ()) :
    (narrowCapture C e).runFrom scope (Γe, k) =
      .ok (([.of (ECtx.toNCtx Γe) (.declLocal .int (.fresh "se" k) (some value)),
             .of (ECtx.toNCtx ((toString (Var.fresh "se" k), .val .int width) :: Γe))
               (capturedNarrowGuard scope (signedCapturedRange width narrow))],
            .name (toString (Var.fresh "se" k))),
          ((toString (Var.fresh "se" k), .val .int width) :: Γe, k + 1)) := by
  have namedCtx : ECtx.toNCtx ((toString (Var.fresh "se" k), .val .int width) :: Γe) =
      (Var.ofName (toString (Var.fresh "se" k)), .val .int) :: ECtx.toNCtx Γe := rfl
  have checked := int_narrow_condition_check (C := C) (ECtx.toNCtx Γe)
    (toString (Var.fresh "se" k)) width (signedNarrowLowerFits width narrow) (signedNarrowUpperFits width narrow)
  unfold narrowCapture
  simp [narrowCheck_source, ElabM.runFrom, nctx, ctx, checkIn, ElabM.lift, captureAs,
    freshCapture, declare, operand, fresh, operation, Nat.not_le.mpr narrow, namedCtx,
    checked, capturedNarrowGuard, signedCapturedRange, bind, ReaderT.bind, StateT.bind, Except.bind,
    pure, ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run, StateT.run', get,
    getThe, MonadStateOf.get, StateT.get, set, StateT.set, read, readThe,
    MonadReaderOf.read, ReaderT.read, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Functor.map, Except.map]
  first | rfl | (split <;> rfl)

end Elaborated

/-- The emitted signed condition reads the newly installed local and tests the
mathematical interval at the declared width. -/
theorem signedCapturedRange_eval (σ : State C Γ) (value : PrimTy.int.Denote) (width : Nat) (narrow : width < 256) :
    (signedCapturedRange width narrow).evalT (σ.push (t := .val .int) value) =
      .ok (decide (-((2 ^ (width - 1) : Nat) : Int) ≤ value.val ∧
        value.val ≤ ((2 ^ (width - 1) - 1 : Nat) : Int))) := by
  by_cases lower : -((2 : Int) ^ (width - 1)) ≤ value.val <;>
    simp [signedCapturedRange, andB, cmpI, litI, Val.evalT, State.push, TEnv.get, BinOp.shortT,
      Simple.evalT, PrimTy.ofLit, BinOp.evalT, BinOp.evalNum,
      TRes.ofOpt, bind, Except.bind, BinOp.evalBool, pure, Except.pure, lower]

/-- On a false condition the actual emitted guard retains the production
revert, assertion, encoded panic or exhaustion for its mode and data flag. -/
theorem capturedNarrowGuard_failure (scope : ElabScope) (condition : Val C Γ .bool) (σ : State C Γ)
    (failure : condition.evalT σ = .ok false) :
    (capturedNarrowGuard scope condition).runR σ = .error
      (match scope.overflow with
       | none => if scope.selfFrame || scope.retainFailureData then
           THalt.ofData (encodePanic Panic.Site.arithmetic.code) else .revert
       | some .checking => if scope.selfFrame || scope.retainFailureData then
           THalt.ofData (encodePanic Panic.Site.arithmetic.code) else .panic
       | some .ignoring => .exhausted) := by
  cases mode : scope.overflow with
  | none =>
    cases data : scope.selfFrame || scope.retainFailureData with
    | false => simp [capturedNarrowGuard, mode, data, Stmt.runR, TRun.require, failure, boolT, bind, Except.bind]
    | true => simpa only [capturedNarrowGuard, mode, data, if_true] using
        panic_guard_source_failure σ condition failure Panic.Site.arithmetic.code
  | some modeValue =>
    cases modeValue with
    | checking =>
      cases data : scope.selfFrame || scope.retainFailureData with
      | false => simp [capturedNarrowGuard, mode, data, OFMode.guardStmt, Stmt.runR, TRun.assert,
          failure, boolT, bind, Except.bind]
      | true => simpa only [capturedNarrowGuard, mode, data, if_true, checking_guard_source] using
          panic_guard_source_failure σ condition failure Panic.Site.arithmetic.code
    | ignoring => simp [capturedNarrowGuard, mode, OFMode.guardStmt, Stmt.runR, TRun.ite,
        failure, boolT, TRun.seq, bind, Except.bind, Except.map]

end Solidity.Correctness.Panic
