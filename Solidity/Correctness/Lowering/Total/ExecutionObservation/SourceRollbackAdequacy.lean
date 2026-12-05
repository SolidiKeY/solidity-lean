import Solidity.Source.Session

/-!
H7309 review candidate, not the canonical @[goal]. No Source semantics change.

The boundaries are completed callLibrary, callAddr, deploy, runTx and
runTxWithPlan invocations, with their actual initial state and full final state.
deployRun additionally appends its actual deployment event. Session prefix
selection retains returned outcomes and treats stuck/timeout as prescribed by
the session evaluator; it is not an extra rollback operation.
callAddr includes its reached instanceAt/transfer/enterInstance and external
emitEvent/envLoop paths; envLoop includes marked credit/reentry/enterInstance.
callLibrary includes argument encoding before mark, callInternal/runMods,
attempt, caller heap restoration, rollback and final preflight. No arbitrary
saved mark or standalone rollbackTo is substituted for those executions.

Ordinary and panic reverts, early depth/payment rejection, and propagated
resource failures are failures, whether returned as Outcome/Except or Halt.
Stuck is evaluator refusal; timeout is horizon exhaustion. Neither is silently
converted to revert. Successful return, including a caught nested failure, is
not a failing enclosing invocation. Catch-handler allocations belong to that
continuing caller; nested invocations are themselves quantified here.

Storage, balances and the entire heap must be restored together, for every
entry state, fuel, runtime plan, body and environment strategy. No empty-heap,
ABI-admission, well-formed-state or termination premise is added. Transactions
and deployments currently clear heap; that behavior is not hidden by a premise.

Events are exactly after.events from the completed evaluator result: rollback
retains call/answer/credit/reentry/resource events, and completed transactions
append their tx event. They are not equated to before.events or filtered.
The reentry constructor records the exact branch of envLoop after its emitted
reenter event, including its actual mark before credit. Its selection/emission premises
identify the reached evaluator branch, not an admission restriction. The
actual depth/static/missing-instance rejection arms are included as well.
Logs are a distinct state component, truncated by actual rollbackTo paths.
-/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy
open Solidity.Source
open Solidity.Roadmap (Address Word Bytes Outcome Request)

/-- All three requested dimensions, including persistent and transient storage. -/
def Restored {E : Env} (before after : St E) : Prop :=
  ((∀ a, (after.ex.world.accounts a).storage = (before.ex.world.accounts a).storage) ∧
    after.ex.transient = before.ex.transient) ∧
  (∀ a, (after.ex.world.accounts a).balance = (before.ex.world.accounts a).balance) ∧
  after.heap = before.heap

/-- Preserve the evaluator's distinction between returned and propagated revert. -/
def OutcomeFails : R Outcome → Prop
  | .ok (.revert _) | .error (.revert _) => True
  | _ => False

def LibraryFails {D : Layout} {rs : List STy} : R (Except Bytes (Vals D rs)) → Prop
  | .ok (.error _) | .error (.revert _) => True
  | _ => False

/-- Each constructor records a whole actual invocation, not its raw rollback. -/
inductive CompletedFailure (E : Env) (before after : St E) : Prop where
  | library (G : Glob E) (F : Fr) (fuel : Nat) (d : Decl)
      {ps rs : List STy} (values : Vals E.layout ps)
      (plan : FailureExecution.RuntimePlan) (result : R (Except Bytes (Vals E.layout rs)))
      (run : (callLibrary G F fuel d values rs plan).run (.nil,before) =
        (result,(.nil,after))) (failed : LibraryFails result) : CompletedFailure E before after
  | address (G : Glob E) (F : Fr) (fuel : Nat) (target : Address)
      (value : Word) (input : Bytes) (static : Bool) (plan : FailureExecution.RuntimePlan)
      (result : R Outcome)
      (run : (callAddr G F fuel target value input static plan).run (.nil,before) =
        (result,(.nil,after))) (failed : OutcomeFails result) : CompletedFailure E before after
  | reentry (G : Glob E) (fuel depth : Nat) (parentStatic : Bool)
      (target sender : Address) (value : Word) (input : Bytes) (static : Bool)
      (plan : FailureExecution.RuntimePlan) (parent : St E)
      (selected : G.callee parent.events = .reenter target sender value input static)
      (emitted : (emitEvent (.reenter target sender value input static) plan).run
        (.nil,parent) = (.ok (),(.nil,before)))
      (result : R Outcome)
      (run : ((do
        if depth ≥ 1024 || (parentStatic && value.val ≠ 0) then pure (.revert [])
        else match ← instanceAt G target with
        | some contract => do
          let saved ← mark
          credit target value
          enterInstance G fuel target sender value input (static || parentStatic)
            contract (depth + 1) saved plan
        | none => pure (.revert [])) : EM E [] Outcome).run (.nil,before) =
          (result,(.nil,after)))
      (failed : OutcomeFails result) : CompletedFailure E before after
  | deploymentEvent (P : SrcProg E) (env : Solidity.Roadmap.SessionEnv)
      (target : Address) (fuel : Nat) (plan : FailureExecution.RuntimePlan) (result : R Outcome)
      (run : (deployRun P env target fuel plan).run (.nil,before) =
        (result,(.nil,after))) (failed : OutcomeFails result) : CompletedFailure E before after
  | deployment (G : Glob E) (fuel : Nat) (contract : String) (target sender : Address)
      (value : Word) (args : Bytes) (plan : FailureExecution.RuntimePlan) (result : R Outcome)
      (run : (deploy G fuel contract target sender value args plan).run (.nil,before) =
        (result,(.nil,after))) (failed : OutcomeFails result) : CompletedFailure E before after
  | transaction (G : Glob E) (fuel : Nat) (request : Request) (result : R Outcome)
      (run : (runTx G fuel request).run (.nil,before) = (result,(.nil,after)))
      (failed : OutcomeFails result) : CompletedFailure E before after
  | plannedTransaction (G : Glob E) (fuel : Nat) (request : Request)
      (points : Solidity.Roadmap.Evm.FailurePoints) (result : R Outcome)
      (run : (runTxWithPlan G fuel request points).run (.nil,before) = (result,(.nil,after)))
      (failed : OutcomeFails result) : CompletedFailure E before after

/-- Exact unrestricted candidate retained for approval or refutation; not a theorem. -/
def Candidate : Prop :=
  ∀ (E : Env) (before after : St E), CompletedFailure E before after → Restored before after

end Solidity.Correctness.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy
