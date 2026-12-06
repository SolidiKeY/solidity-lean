import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Recursive.CallerCoverage

/-! Concrete assembly controls. These kernel statements retain complete mutable
state and distinguish fresh checking, reuse without an event, and refusal.
Public fresh/reused success and refusal are derived from actual runs.
-/
namespace Solidity.Examples.Lowering.Sim.AssociationV2.Recursive.CallerCoverage

open Solidity.ElabCallTrace
open Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive
open Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive.CallerCoverage
open Candidate

local instance : FreshNames := Solidity.Goals.Shrink.Lowering.productionNames

private def callerMemo : CallMemo := { starts := [("caller", 17)] }

/-- A nonzero counter and nonempty memo survive fresh assembly; the checked
child gets its own empty locals and memo, not the caller's mutable snapshot. -/
example (hk : Solidity.Goals.elabKernelTotal) (sc : ElabScope) (locals : ECtx) :
    assembleCallTrace "f" [] [] Args.nil .none none [] [] []
      (some (recDepth, maker sc (locals, 11) callerMemo)) sc (locals, 11) callerMemo =
        .ok (((call [] sc (locals, 11), some (event sc (locals, 11) callerMemo)),
          (locals, 11)), callerMemo) ∧
    (event sc (locals, 11) callerMemo).loweringScope = sc ∧
    (event sc (locals, 11) callerMemo).frameInput.outer = sc ∧
    (event sc (locals, 11) callerMemo).beforeLower = ((locals, 11), callerMemo) ∧
    (event sc (locals, 11) callerMemo).afterLower = ((locals, 11), callerMemo) ∧
    (event sc (locals, 11) callerMemo).frameOutput.afterLocals = ([], 11) ∧
    (event sc (locals, 11) callerMemo).frameOutput.afterMemo = {} :=
  ⟨assembled hk [] sc (locals, 11) callerMemo, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def priorFrame : RecFrame :=
  { name := "f", params := [], rets := [], depth := 4,
    below := ⟨modifiedC, [], fun _ => Prog.recBase⟩ }

private def reused (rf : RecFrame) :
    Solidity.Correctness.Lowering.Sim.AssociationV2.Occurrence.Maker modifiedC :=
  fun F _ => if rf.below.frame == F then pure (rf.below.get modifiedC F, none)
    else throw "internal: f's recursive frame has another context"

/-- Actual reused assembly emits no new event and preserves both mutable layers.
The opaque existing thunk is retained through its public get operation. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    assembleCallTrace "f" [] [] Args.nil .none none [] [] []
      (some (priorFrame.depth, reused priorFrame)) sc st memo =
        .ok (((SStmt.of [] (.callRec "f" 4 Args.nil CallRet.none
          (priorFrame.below.get modifiedC [])), none), st), memo) := rfl

/-- A mismatched reused context really refuses; no event or successful final
state is fabricated for the error branch. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let bad := { priorFrame with below := ⟨modifiedC, [.val .bool], fun _ => Prog.recBase⟩ }
    assembleCallTrace "f" [] [] Args.nil .none none [] [] []
      (some (bad.depth, reused bad)) sc st memo =
        .error "internal: f's recursive frame has another context" := rfl

/-- The actual public call on the candidate contract refuses an empty function-value call before
lowering or checking any frame, for arbitrary complete caller state. -/
example (hk : Solidity.Goals.elabKernelTotal) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    elabCallRet modifiedC callValueName [] none 256 true false false false sc st memo =
      .error "internal: a call through a value with no callee" := by
  rw [public_call_eq hk]
  rfl

/-- Its actual traced route has the same refusal, without an invented event. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    elabCallRetWithTraceV2 modifiedC (elabRec modifiedC ()) callValueName [] none
      256 true false false false sc st memo =
        .error "internal: a call through a value with no callee" := rfl

/-- The public fresh route and its present event preserve a nonempty memo. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    elabCallRet modifiedC "f" [] none 256 false false false false callerScope ([], 11) callerMemo =
      .ok ((([call [] callerScope ([], 11)], none, []), ([], 11)), callerMemo) ∧
    elabCallRetWithTraceV2 modifiedC (elabRec modifiedC ()) "f" [] none
      256 false false false false callerScope ([], 11) callerMemo =
      .ok (((([call [] callerScope ([], 11)], none, []),
        some (event callerScope ([], 11) callerMemo)), ([], 11)), callerMemo) :=
  ⟨public_run hk 11 callerMemo, traced_run hk 11 callerMemo⟩

/-- The reused caller's actual trace has no new checked-frame event. -/
private theorem reused_trace (counter : Nat) (memo : CallMemo) :
    elabCallRetWithTraceV2 modifiedC (elabRec modifiedC ()) "f" [] none
      256 false false false false { callerScope with recs := [priorFrame] } ([], counter) memo =
      .ok (((([SStmt.of [] (.callRec "f" 4 Args.nil CallRet.none
        (priorFrame.below.get modifiedC []))], none, []), none), ([], counter)), memo) := by
  have core : elabCallRetCoreTraceV2 modifiedC (elabRec modifiedC ()) "f" [] none
      256 false false false false { callerScope with recs := [priorFrame] } ([], counter) memo =
      .ok (((([SStmt.of [] (.callRec "f" 4 Args.nil CallRet.none
        (priorFrame.below.get modifiedC []))], none, []), none), ([], counter)), memo) := by
    change ((ElabM.lift (calldataCheck
      (modifiedC.funs.take 0 ++ (modifiedC.funs.drop 0).filter
        (fun e => (recPartnersC modifiedC "f").contains e.1)) 8 [] [] [] []))
      { callerScope with recs := [priorFrame] } ([], counter) memo).bind _ = _
    rw [calldataCheck_empty_body]
    rfl
  rw [elabCallRetWithTraceV2_integration_eq]
  simp only [classified, Bool.not_true, Bool.and_false, Bool.false_and]
  change (elabCallRetCoreTraceV2 modifiedC (elabRec modifiedC ()) "f" [] none
    256 false false false false { callerScope with recs := [priorFrame] }
    ([], counter) memo).bind _ = _
  rw [core]
  rfl

/-- The actual public reused route retains the prior thunk and complete state. -/
example (hk : Solidity.Goals.elabKernelTotal) (counter : Nat) (memo : CallMemo) :
    elabCallRet modifiedC "f" [] none 256 false false false false
      { callerScope with recs := [priorFrame] } ([], counter) memo =
      .ok ((([SStmt.of [] (.callRec "f" 4 Args.nil CallRet.none
        (priorFrame.below.get modifiedC []))], none, []), ([], counter)), memo) :=
  (public_success_iff_trace hk modifiedC "f" [] none 256 false false false false
    _ _ _ _ _ _).mpr ⟨none, reused_trace counter memo⟩

#print axioms core_run
#print axioms traced_run
#print axioms public_run
#print axioms caller_provenance
#print axioms recursiveCoverage
#print axioms coverage
#print axioms selected_functions
#print axioms assembled
#print axioms checked_assembly
#print axioms child_event
#print axioms child_receipt
#print axioms associated_child

end Solidity.Examples.Lowering.Sim.AssociationV2.Recursive.CallerCoverage
