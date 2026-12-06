import Solidity.Correctness.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy
open Solidity.Source
open Solidity.Roadmap (Address Word Bytes)
open Solidity.Correctness.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy

def E : Env := ⟨[]⟩
def program : Program E where
  body _ := none
  consts _ := none
  inits _ := []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := ["C"]
def fixed : Solidity.Roadmap.Fixed where
  evm := {
    keccak := fun _ => 0
    keccak_lt := fun _ => by decide
    precompile := fun _ _ => none
    precompileGas := fun _ _ => 0 }
  ledger := fun balance _ address => balance address
  regionLen := 1
  rootSlots := 1
def caller : Address := ⟨1,by decide⟩
def externalTarget : Address := ⟨2,by decide⟩
def creditor : Address := ⟨3,by decide⟩
def one : Word := ⟨1,by decide⟩
def zero : Word := ⟨0,by decide⟩
def glob : Glob E := ⟨program,.legacy,fixed,fun _ => zero,fun _ _ => false,
  fun _ => .credit creditor one,zero⟩
def frame : Fr := { this := caller, sender := caller, value := zero, static := false, contract := "C" }

/-- A funded caller, an external target and a registered receiver at max balance. -/
def before : St E := { St.init E with
  ex := ((St.init E).ex.apply (.account caller fun a => a.withBalance 2)).apply
    (.account creditor fun a => { a with balance := 2^256-1, code := some 0 }) }
def afterDebit : St E := { before with
  ex := before.ex.apply (.account caller fun a => a.withBalance 1)
  events := [.call externalTarget one [] false,.credit creditor one] }
def actual := (callAddr glob frame 3 externalTarget one [] false).run (.nil,before)

/-- Completed callAddr, including its reached envLoop; no raw rollback wrapper. -/
theorem completed : actual = (.error (.revert []),(.nil,afterDebit)) := by rfl

/-- The actual completed failure is in the unrestricted candidate's domain. -/
theorem reached : CompletedFailure E before afterDebit :=
  .address glob frame 3 externalTarget one [] false none (.error (.revert [])) completed True.intro

/-- Revert retains the debit: the required balance equality is false. -/
theorem balance_changed :
    (afterDebit.ex.world.accounts caller).balance ≠ (before.ex.world.accounts caller).balance := by
  decide

/-- Kernel refutation of the exact full candidate, without a new axiom. -/
theorem candidate_false : ¬ Candidate := by
  intro claim
  exact balance_changed ((claim E before afterDebit reached).2.1 caller)

/-- The two emitted events survive this failed boundary exactly in order. -/
theorem actual_events : actual.2.2.events =
    [.call externalTarget one [] false,.credit creditor one] := by rfl

/-- Exhaustion is not reclassified as revert. -/
theorem timeout_control :
    ¬ OutcomeFails ((callAddr glob frame 0 externalTarget one [] false).run (.nil,before)).1 := by
  exact not_false

/-- Returned external revert reaches rollback, unlike propagated Halt.revert. -/
def returnedGlob : Glob E := { glob with callee := fun _ => .answer (.revert []) }
def returned := (callAddr returnedGlob frame 3 externalTarget one [] false).run (.nil,before)
theorem returned_revert : returned.1 = .ok (.revert []) := by rfl
theorem returned_balance : (returned.2.2.ex.world.accounts caller).balance =
    (before.ex.world.accounts caller).balance := by rfl

/-- A real function body allocates two bytes before reverting. -/
def functionDecl : Decl := ⟨.function,"f",some "C",false,
  .function (.ident "f") .nil (some .external) none .nil false none .nil .none⟩
def allocationEnv : Env := ⟨[functionDecl]⟩
def allocation : RExpr allocationEnv [] (.bytes .memory) :=
  .newArray rfl (.conv (.const (Q.ofInt 2))
    (.inl (by decide)) : RExpr allocationEnv [] (.int IntTy.u256)) rfl
def allocatingBody : RBody allocationEnv := ⟨[],[],false,[],[],
  .stmt (.expr allocation) (.stmt (.expr (.builtin .revert .nil rfl)) .nil),[]⟩
def allocatingProgram : Program allocationEnv where
  body _ := some allocatingBody
  consts _ := none
  inits _ := []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := ["C"]
def allocatingGlob : Glob allocationEnv :=
  ⟨allocatingProgram,.legacy,fixed,fun _ => zero,fun _ _ => false,
    fun _ => .answer (.success []),zero⟩
def heapSeed : St allocationEnv := { St.init allocationEnv with
  heap := (Heap.empty.alloc ⟨.bytes .memory,Data.bytes [0xAA,0xBB]⟩).1 }
def libraryRun := (callLibrary allocatingGlob frame 20 functionDecl Vals.nil []).run (.nil,heapSeed)

/-- The body really allocates; this is not an immediate-revert control. -/
theorem allocation_reached :
    ((callInternal allocatingGlob frame 19 functionDecl Vals.nil []).run
      (.nil,St.init allocationEnv)).2.2.heap.next = 1 := by rfl

/-- The actual library entry and exit restore the entire saved caller heap. -/
theorem library_allocation_revert : libraryRun.1 = .ok (.error []) ∧
    libraryRun.2.2.heap = heapSeed.heap := by constructor <;> rfl

def instanceSeed : St allocationEnv := { heapSeed with
  ex := heapSeed.ex.apply (.account creditor fun a => { a with code := some 0 }) }
def instanceRun := (callAddr allocatingGlob frame 23 creditor zero
  (allocatingGlob.selector (sigOf allocationEnv.layout "f" [])) false).run (.nil,instanceSeed)

/-- Actual lookup, transfer, instance entry, body and caller heap restoration. -/
theorem instance_allocation_revert : instanceRun.1 = .ok (.revert []) ∧
    instanceRun.2.2.heap = instanceSeed.heap := by constructor <;> rfl

/-- A missing function body is refusal, not an ordinary failure outcome. -/
theorem refusal_control :
    (callLibrary glob frame 3 functionDecl Vals.nil []).run (.nil,before) =
      (.error (.stuck "function without a body"),(.nil,before)) := by rfl

/-- Source try/catch catches the instance revert and allocates its error bytes. -/
def catchStatement : RStmt allocationEnv [] false .body [] [] :=
  .tryCall (.this "C") functionDecl rfl .nil .nil true .nil
def caught := (execS allocatingGlob { frame with this := creditor } 30 0 none
  catchStatement Locals.nil).run (.nil,instanceSeed)
theorem caught_allocation : caught.1 = .ok (.normal .nil) ∧
    caught.2.2.heap.next = 2 ∧ caught.2.2.heap.get 0 = instanceSeed.heap.get 0 := by
  constructor
  · rfl
  · constructor <;> rfl

/-- A reached resource cut preserves its Halt.revert classification. -/
def cutPlan : Solidity.Roadmap.Evm.FailurePoints where
  tx _ := .runs 257 none
  frame _ := some 1
def cutRun := (FailureExecution.frame (some cutPlan)
  (callAddr glob frame 3 externalTarget one [] false (some cutPlan))).run (.nil,before)
theorem propagated_cut : cutRun.1 = .error (.revert []) ∧
    (cutRun.2.2.ex.world.accounts caller).balance = 1 ∧
    cutRun.2.2.events = [.call externalTarget one [] false] := by
  constructor
  · rfl
  · constructor <;> rfl

/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms completed
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.candidate_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms candidate_false
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.actual_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms actual_events
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.timeout_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms timeout_control
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.returned_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returned_balance
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.allocation_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms allocation_reached
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.library_allocation_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms library_allocation_revert
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.instance_allocation_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms instance_allocation_revert
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.refusal_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refusal_control
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.caught_allocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms caught_allocation
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy.propagated_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms propagated_cut
end Solidity.Examples.Lowering.Total.ExecutionObservation.SourceRollbackAdequacy
