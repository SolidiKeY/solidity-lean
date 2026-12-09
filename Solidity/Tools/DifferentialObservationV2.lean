import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.RunFuel

/-! Actual intrinsic results and the approved transaction continuation policy.
These carriers do not certify compiler correspondence or complete wire capture.
Identity strings require the separate importer/source binding at the producer. -/
namespace Solidity.Tools.DifferentialObservationV2

inductive DispatchOrigin where
  | scalarRangeGuard
  | nonpayableConstructorGuard
  | interpreter (fuel : Nat) (programIdentity : String)
  deriving Repr, DecidableEq

/-- An error carries no intermediate state. Only ordinary reverts have a
certified continuation; generic panic, divergence and exhaustion remain distinct
raw results with no certified next state under this replay profile. -/
def nextState {C H Γ} (entered : State C []) :
    TRes (Out C H Γ) → Option (State C [])
  | .ok o => some o.st.glob
  | .error .revert => some entered
  | .error (.revertWith _) => some entered
  | .error .panic | .error .diverge | .error .exhausted => none

structure StepCapture (C : Contract) where
  before : State C []
  entered : State C []
  outCtx : Ctx
  origin : DispatchOrigin
  actual : TRes (Out C entered.H outCtx)
  committed : Option (State C [])

/-- Carrier fields alone are not evidence of a faithful producer. This checks
regular-call entry/continuation linkage only, not constructor entry, origin
or program-identity authentication. -/
def StepCapture.RegularCallCoherent {C} (c : StepCapture C) : Prop :=
  c.entered = c.before.transactionEntry ∧ c.committed = nextState c.entered c.actual

/-- Retain the result of the existing interpreter, including its full Out and
heap-extension evidence, using the existing observation operation. Fuel remains
1000 exactly as in the actual Upstream route. This helper is for the regular
external-call interpreter branch only. Constructor entry and dispatch guards
require their own faithful producers; they must not use this reset implicitly.
No new evaluator is introduced. -/
def captureRun {C Γ} (before : State C []) (programIdentity : String)
    (program : Prog C [] Γ) : StepCapture C :=
  let entered := before.transactionEntry
  let actual := (ExecutionObservation.observe (Prog.runF 1000 program entered)).result
  { before, entered, outCtx := Γ, origin := .interpreter 1000 programIdentity,
    actual, committed := nextState entered actual }

theorem captureRun_coherent {C Γ} (before : State C []) (id : String)
    (program : Prog C [] Γ) : (captureRun before id program).RegularCallCoherent := ⟨rfl, rfl⟩

theorem captureRun_actual {C Γ} (before : State C []) (id : String)
    (program : Prog C [] Γ) :
    (captureRun before id program).actual = Prog.runF 1000 program before.transactionEntry := rfl

/-- Successful continuation retains all global fields, not just return bytes. -/
theorem nextState_ok {C H Γ} (entered : State C []) (out : Out C H Γ) :
    nextState entered (.ok out) = some out.st.glob := rfl

/-- Revert restores the complete entered state, including context and ledger. -/
theorem nextState_revert {C H Γ} (entered : State C []) :
    nextState entered (.error .revert : TRes (Out C H Γ)) = some entered := rfl

theorem nextState_revertWith {C H Γ} (entered : State C []) (data : List UInt8) :
    nextState entered (.error (.revertWith data) : TRes (Out C H Γ)) = some entered := rfl

/-- No certified continuation is confused with a successful rollback. -/
theorem nextState_incomplete {C H Γ} (entered : State C []) :
    nextState entered (.error .panic : TRes (Out C H Γ)) = none ∧
    nextState entered (.error .diverge : TRes (Out C H Γ)) = none ∧
    nextState entered (.error .exhausted : TRes (Out C H Γ)) = none := ⟨rfl, rfl, rfl⟩

/-- A coherent capture cannot invent a failed intermediate state as its
continuation, even if its raw result contains arbitrary failure payload bytes. -/
theorem StepCapture.rollback {C} (c : StepCapture C) (h : c.RegularCallCoherent)
    (failed : c.actual = .error .revert ∨ ∃ data, c.actual = .error (.revertWith data)) :
    c.committed = some c.entered := by
  rw [h.2]
  rcases failed with hr | ⟨data, hr⟩
  · rw [hr]; rfl
  · rw [hr]; rfl

end Solidity.Tools.DifferentialObservationV2
