import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Recursive.CallerCoverage

/-! Concrete assembly controls. These kernel statements retain complete mutable
state and distinguish fresh checking, reuse without an event, and refusal.
A public early-refusal control is also proved; successful public caller reachability
remains unfinished.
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

#print axioms selected_functions
#print axioms assembled
#print axioms checked_assembly
#print axioms child_event
#print axioms child_receipt
#print axioms associated_child

end Solidity.Examples.Lowering.Sim.AssociationV2.Recursive.CallerCoverage
