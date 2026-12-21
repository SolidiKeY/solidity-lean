import Solidity.Yul.Composition.RethrowPhysical

/-! Actual Source runtime declaration/block over the captured heap reference.
No Source evaluator, try selector, function/frame or physical layout is replaced. -/
namespace Solidity.Yul.Composition.RuntimeBlockPhysical
open Solidity.Yul.Views Solidity.Yul.Views.Controls LocalPhysicalControls

/-- Real typed declaration; initializer reads the already bound bytes local. -/
def aliasDecl {E : Source.Env} {Γ : Source.RCtx} (index : Source.Idx Γ (.bytes .memory)) :
    Source.RStmt E [] false ⟨false,false⟩ Γ (.bytes .memory::Γ) :=
  .declInit (.local index) rfl

def aliasItems {E : Source.Env} {Γ : Source.RCtx} (index : Source.Idx Γ (.bytes .memory)) :
    Source.RItems E [] false ⟨false,false⟩ Γ (.bytes .memory::Γ) :=
  .stmt (aliasDecl index) (.stmt (.rethrow .here) .nil)

def aliasBlock {E : Source.Env} {Γ : Source.RCtx} (index : Source.Idx Γ (.bytes .memory)) :
    Source.RStmt E [] false ⟨false,false⟩ Γ Γ := .block (aliasItems index)

/-- Actual evalE local, convRV identity, getV and runtime local extension. -/
theorem declare_run {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (index : Source.Idx Γ (.bytes .memory)) (inside : Source.Locals E.layout Γ) (state : Source.St E) :
    (Source.execS G F (fuel+2) 0 none (aliasDecl index) inside).run (.nil,state) =
      (Except.ok (.normal (.cons (inside.get index) inside)),(.nil,state)) := by
  unfold aliasDecl
  rw [Source.execS]
  rfl

theorem tail_run {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel address : Nat)
    (bytes : List UInt8) (index : Source.Idx Γ (.bytes .memory)) (inside : Source.Locals E.layout Γ)
    (state : Source.St E) (reference : inside.get index = .memRef rfl address)
    (found : state.heap.get address = some ⟨.bytes .memory,.bytes bytes⟩) :
    (Source.execItems G F (fuel+2) 0 none
      (.stmt (.rethrow index) .nil : Source.RItems E [] false ⟨false,false⟩ _ _) inside).run (.nil,state) =
      (Except.error (.revert bytes),(.nil,state)) := by
  rw [Source.execItems,Source.Hoare.run_bind,RethrowPhysical.exec_rethrow_succ G F fuel address bytes inside index state reference found]

theorem items_run {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel address : Nat)
    (bytes : List UInt8) (index : Source.Idx Γ (.bytes .memory)) (inside : Source.Locals E.layout Γ)
    (state : Source.St E) (reference : inside.get index = .memRef rfl address)
    (found : state.heap.get address = some ⟨.bytes .memory,.bytes bytes⟩) :
    (Source.execItems G F (fuel+3) 0 none (aliasItems index) inside).run (.nil,state) =
      (Except.error (.revert bytes),(.nil,state)) := by
  unfold aliasItems
  rw [Source.execItems,Source.Hoare.run_bind,declare_run]
  dsimp only
  rw [Source.Hoare.run_bind,tail_run G F fuel address bytes .here _ state reference found]

theorem block_run {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel address : Nat)
    (bytes : List UInt8) (index : Source.Idx Γ (.bytes .memory)) (inside : Source.Locals E.layout Γ)
    (state : Source.St E) (reference : inside.get index = .memRef rfl address)
    (found : state.heap.get address = some ⟨.bytes .memory,.bytes bytes⟩) :
    (Source.execS G F (fuel+4) 0 none (aliasBlock index) inside).run (.nil,state) =
      (Except.error (.revert bytes),(.nil,state)) := by
  unfold aliasBlock
  rw [Source.execS,Source.Hoare.run_bind,items_run G F fuel address bytes index inside state reference found]

/-- Existing Source statement runner, with its actual empty evaluator context. -/
def executeBound {E : Source.Env} {Γ Δ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (index : Source.Idx Δ (.bytes .memory)) (inside : Source.Locals E.layout Δ) : Source.EM E Γ (List UInt8) := do
  let _ ← Source.EM.sub .nil (Source.execS G F fuel 0 none (aliasBlock index) inside)
  pure []

theorem execute_bound_run {E : Source.Env} {Γ Δ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel address : Nat)
    (bytes : List UInt8) (index : Source.Idx Δ (.bytes .memory)) (inside : Source.Locals E.layout Δ)
    (outer : Source.Locals E.layout Γ) (state : Source.St E)
    (reference : inside.get index = .memRef rfl address)
    (found : state.heap.get address = some ⟨.bytes .memory,.bytes bytes⟩) :
    (executeBound G F (fuel+4) index inside).run (outer,state) =
      (Except.error (.revert bytes),(outer,state)) := by
  unfold executeBound
  rw [Source.Hoare.run_bind,ScopeCatchPhysical.sub_run,block_run G F fuel address bytes index inside state reference found]

/-- Only a name for the ACTUAL Heap.alloc post-state used in allocRef's law. -/
def allocatedState {E : Source.Env} (state : Source.St E) (bytes : List UInt8) : Source.St E :=
  {state with heap := (state.heap.alloc ⟨.bytes .memory,.bytes bytes⟩).1}

def caught {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (result : Except Source.Halt (List UInt8)) : Source.EM E Γ (List UInt8) :=
  match result with
  | .ok bytes => pure bytes
  | .error (.revert bytes) => do
    let (ref,_) ← HeapCatchPhysical.allocateRead F bytes
    let outer ← Source.EM.locals
    executeBound G F fuel .here (.cons ref outer)
  | .error halt => Source.EM.halt halt

/-- Consumer of the actual halt-capture operation. It is NOT Source.tryStmt. -/
def runtime {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (action : Source.EM E Γ (List UInt8)) :
    Source.EM E Γ (List UInt8) := do
  let result ← Source.EM.attempt action
  caught G F fuel result

def fromOutcome {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (outcome : Solidity.Roadmap.Outcome) :
    Source.EM E Γ (List UInt8) := runtime G F fuel (Source.reraise outcome)




theorem timeout {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (outer : Source.Locals E.layout Γ) (state : Source.St E) :
    (runtime G F fuel (Source.EM.halt .timeout)).run (outer,state) = (Except.error .timeout,(outer,state)) := rfl

theorem stuck {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (why : String)
    (outer : Source.Locals E.layout Γ) (state : Source.St E) :
    (runtime G F fuel (Source.EM.halt (.stuck why))).run (outer,state) = (Except.error (.stuck why),(outer,state)) := rfl

def externalResult {E : Source.Env} {Γ : Source.RCtx} (returns : List Source.STy)
    (outcome : Solidity.Roadmap.Outcome) : Source.EM E Γ (List UInt8) := do
  let _ ← Source.extReturn returns outcome
  pure []



def sample (G : Source.Glob originEnv) (bytes : List UInt8) (fuel : Nat) :=
  AttemptPhysical.companion (fromOutcome G packedStepFrame fuel (.revert bytes))
    ScopeCatchPhysical.outer AttemptPhysical.input











#print axioms declare_run
#print axioms block_run
end Solidity.Yul.Composition.RuntimeBlockPhysical
