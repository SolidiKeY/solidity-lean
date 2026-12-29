import Solidity.Backend.Passes.SourceCallProducer
import Solidity.Backend.WorldCalls.ClosedSourceConsumers
import Solidity.Backend.WorldCalls.SelfControls
import Solidity.Backend.WorldCalls.SourceSelfDispatch

/-!
# Mutation kills: compiled external calls

Each theorem is a law of a definition of `Backend/WorldCalls/` that one small change of the
definition breaks, where the modules depending on the definition still checked.  The
docstrings name the change.
-/

namespace Solidity.MutationKillsBackendWorldCalls
open Solidity.Source
open Solidity.Roadmap (Outcome Bytes)
open Solidity.Lowering.Readonly
open Solidity.Backend.WorldCalls
variable {E : Env} {Γ : RCtx} {dn : DeclName} {ps rs : List STy}

/-- The identity of an invocation carries its own types, the captured value and input, the
effective static mode and the callee's depth.  Mutants of `identity`: value `0`, the input
without its last byte, parameters and returns swapped, only the requested static mode, the
caller's depth. -/
theorem identity_call (i : InvocationFrame.Invocation E Γ dn ps rs) :
    (identity i).parameters = ps ∧ (identity i).returns = rs ∧
      (identity i).value = i.captured.value ∧ (identity i).input = i.captured.input ∧
      (identity i).static = i.mode ∧ (identity i).depth = i.frame.depth + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A funded self-call, within the depth limit and sending no value if the caller's frame
is static, whose dispatch succeeds in `calleeFrame` succeeds with that dispatch's data and final state, under
the caller's memory.  Mutants of `calleeFrame`: value `0`, the input without its last byte,
the caller's depth.  Mutant of `SelfPremises`: the account may hold any contract's code. -/
theorem self_call_runs_calleeFrame {i : InvocationFrame.Invocation E Γ dn ps rs}
    (p : SelfCalls.SelfPremises i) (n : Nat) (horizon : i.horizon = n + 2)
    (depth : ¬ i.frame.depth ≥ 1024)
    (guard : (i.frame.static && decide (i.captured.value.val ≠ 0)) = false)
    (enough : i.captured.value.val ≤ (i.after.2.ex.world.accounts i.frame.this).balance)
    (data : Bytes) (dirty : St E)
    (body : (dispatch i.global (SelfCalls.calleeFrame i) n i.captured.input).run
      (L0 E, {i.after.2 with heap := Source.Heap.empty}) = (.ok data, (L0 E, dirty))) :
    i.RawAt (.ok (.success data)) {dirty with heap := i.after.2.heap} := by
  have lookup := p.codeAtSelf
  unfold SelfCalls.calleeFrame at body
  unfold InvocationFrame.Invocation.RawAt
  rw [p.receiver] at lookup body ⊢
  rw [horizon]
  exact SourceSelfDispatch.success i.global i.frame n i.captured.value i.captured.input data
    i.requested i.frame.contract i.after.2 dirty (L0 E) depth guard lookup enough body

/-- The premises of the control self-call `C.cb()`. -/
def selfPremises : SelfCalls.SelfPremises SelfControls.origin where
  toPremises := Backend.Passes.SourceCallProducer.premises SelfControls.origin
  receiver := SelfControls.receiver_self
  codeAtSelf := SelfControls.actual_code

/-- The control self-call meets every hypothesis of `self_call_runs_calleeFrame`. -/
example : ∃ dirty : St SemanticsExamples.EB, SelfControls.origin.RawAt (.ok (.success []))
    {dirty with heap := SelfControls.origin.after.2.heap} :=
  ⟨_, self_call_runs_calleeFrame selfPremises 28 rfl (by decide) rfl (by decide) [] _ rfl⟩

/-- The source bridge keeps the client's code, observation and step.
Mutant of `SourceBridge.premises`: every observation holds. -/
theorem bridge_keeps (i : InvocationFrame.Invocation E Γ dn ps rs) (code : Code)
    (Observed : Identity → Evm.Machine → Evm.Out → Except Halt Outcome → Prop)
    (Step : Identity → Evm.Machine → Except Halt Outcome → St E → Evm.Out → Prop)
    (bound execution observed phaseRun history) :
    let p := SourceBridge.premises i code Observed Step bound execution observed phaseRun history
    p.code = code ∧ p.Observed = Observed ∧ p.Step = Step :=
  ⟨rfl, rfl, rfl⟩

/-- So does the adapter that supplies the history itself.
Mutant of `ClosedSourceConsumers.premises`: every observation holds. -/
theorem closed_keeps (i : InvocationFrame.Invocation E Γ dn ps rs) (code : Code)
    (Observed : Identity → Evm.Machine → Evm.Out → Except Halt Outcome → Prop)
    (Step : Identity → Evm.Machine → Except Halt Outcome → St E → Evm.Out → Prop)
    (bound execution observed phaseRun) :
    let p := ClosedSourceConsumers.premises i code Observed Step bound execution observed phaseRun
    p.code = code ∧ p.Observed = Observed ∧ p.Step = Step :=
  ⟨rfl, rfl, rfl⟩

open PaymentControl

/-- The control machine starts without money: paying one wei is refused with status `0`.
Mutant of `PaymentControl.initial`: every balance is `1`. -/
theorem initial_cannot_pay :
    Evm.run [.push (.val address), .push one, .call] initial =
      .ok {initial with stack := [.val ⟨0, by decide⟩]} 0 := rfl

/-- A refused payment is not observed as a successful call.
Mutant of `PaymentControl.Observed`: the status word is not looked at. -/
theorem refused_not_observed (key : Identity) (out : Evm.Out)
    (raw : Except Halt Outcome) :
    ¬ Observed key {initial with accepts := fun _ _ => false} out raw := by
  rintro ⟨_, entered, returned, _, push, body, status, _⟩
  cases push
  cases body
  cases status

/-- Running the push part of the control's code only places the marker.
Mutant of `PaymentControl.premises`: the push part runs the CALL too. -/
theorem premises_push : Evm.run premises.code.push initial = .ok pushed 0 := rfl

end Solidity.MutationKillsBackendWorldCalls

/-- info: 'Solidity.MutationKillsBackendWorldCalls.identity_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendWorldCalls.identity_call
/-- info: 'Solidity.MutationKillsBackendWorldCalls.self_call_runs_calleeFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendWorldCalls.self_call_runs_calleeFrame
/-- info: 'Solidity.MutationKillsBackendWorldCalls.bridge_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendWorldCalls.bridge_keeps
/-- info: 'Solidity.MutationKillsBackendWorldCalls.closed_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendWorldCalls.closed_keeps
/-- info: 'Solidity.MutationKillsBackendWorldCalls.initial_cannot_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendWorldCalls.initial_cannot_pay
/-- info: 'Solidity.MutationKillsBackendWorldCalls.refused_not_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendWorldCalls.refused_not_observed
/-- info: 'Solidity.MutationKillsBackendWorldCalls.premises_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendWorldCalls.premises_push
