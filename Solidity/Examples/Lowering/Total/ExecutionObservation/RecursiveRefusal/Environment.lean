import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment
import Solidity.Source.FundsControls

/-! Executed environment-edge controls over an installed payable contract.
The decorated body refuses after dispatch; primitive prefix operations and the
complete receipt are pinned separately from the propagation theorem. -/
namespace Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment
open Solidity.Source Solidity.Source.AssumptionV2
open Solidity.Source.AssumptionV2.Traversal Solidity.Roadmap
open Solidity.Source.SemanticsExamples (word selOf)

abbrev E := FundsControls.E
abbrev target := FundsControls.target
abbrev sender := FundsControls.sender
abbrev other := FundsControls.other

def input : Bytes := selOf "pay()"
def payDecl : Decl := ⟨.function, "pay", some "Funds", false, FundsControls.declaration⟩
def request (address : Address) : Event := .reenter address sender (word 0) input false

def strategy (mode : Nat) (events : List Event) : Move :=
  if mode == 1 && events.isEmpty then .credit target (word 0)
  else if mode == 2 && events.isEmpty then .reenter other sender (word 0) input false
  else .reenter target sender (word 0) input false

def base (mode : Nat) : Glob E :=
  { FundsControls.glob .legacy (word 0) with callee := strategy mode }
def source (mode : Nat) : Glob E := FamilyExamples.calleeGlob (base mode)
def program (mode : Nat) : Program (source mode).prog := FamilyExamples.calleeProgram (base mode)
def initial : State E [] := (.nil, FundsControls.initial)
def events (history : List Event) : St E := { FundsControls.initial with events := history }
def funded (state : St E) : St E :=
  { state with ex := state.ex.apply (.account target fun account => account.withBalance 0) }
def frame : Fr :=
  { this := target, sender := sender, value := word 0, static := false,
    contract := "Funds", depth := 1, cd := input, checked := true }
def receipt (mode : Nat) (path : List Nat) (state : St E) : Refusal E :=
  ⟨[], ⟨.items (FamilyExamples.calleeGuard E) (.nil : Items E [] false .body [] []),
    path ++ [1, 0, 0, 0, 0], [payDecl], source mode, frame, 0, none, none, true⟩,
    (.nil, state), (.nil, state)⟩
def root (fuel _mode : Nat) : Config E := Config.of fuel (.environment [] [] 0 false) initial

/-- Actual installed-instance entry refuses before a reentered event can be emitted. -/
theorem entry_run :
    (root 10 0).run (source 0) (program 0) none =
      (.error (.refused (receipt 0 [] (funded (events [request target])))),
        (.nil, funded (events [request target]))) := by rfl

/-- The selected entry child has the same receipt and is connected by the public edge. -/
theorem entry_edge :
    let entered := funded (events [request target])
    let child := Config.of 9 (.entry [1] [] target sender (word 0) input false "Funds" 1
      (0, 0, Heap.empty)) (.nil, entered)
    EnvironmentEdge (source 0) (program 0) none (root 10 0) child ∧
      child.Refused (source 0) (program 0) none (receipt 0 [] entered) := by
  refine ⟨.entry 9 [] [] 0 false target sender (word 0) input false "Funds" (0, 0, Heap.empty)
    initial initial (.nil, events [request target]) (.nil, events [request target])
    (.nil, events [request target]) (.nil, funded (events [request target])) FundsControls.initial
    rfl rfl rfl (by decide) rfl rfl rfl, ?_⟩
  rfl

/-- Credit changes the journal before the continuation enters the refused body. -/
theorem credit_run :
    let history := [.credit target (word 0), request target]
    let final := funded (funded (events history))
    (root 11 1).run (source 1) (program 1) none =
      (.error (.refused (receipt 1 [0] final)), (.nil, final)) := by rfl

/-- Credit continuation is actually refused, not merely present in the syntax. -/
theorem credit_edge :
    let entered := funded (events [.credit target (word 0)])
    let child := Config.of 10 (.environment [0] [] 0 false) (.nil, entered)
    let final := funded (funded (events [.credit target (word 0), request target]))
    EnvironmentEdge (source 1) (program 1) none (root 11 1) child ∧
      child.Refused (source 1) (program 1) none (receipt 1 [0] final) := by
  refine ⟨.credit 10 [] [] 0 false target (word 0) (some "Funds") initial initial
    (.nil, events [.credit target (word 0)]) (.nil, events [.credit target (word 0)])
    (.nil, funded (events [.credit target (word 0)])) FundsControls.initial
    rfl rfl rfl rfl rfl, ?_⟩
  rfl

/-- An ordinary unknown-instance rejection is emitted before the later refusal. -/
theorem reentered_run :
    let history := [request other, .reentered (.revert []), request target]
    let final := funded (events history)
    (root 11 2).run (source 2) (program 2) none =
      (.error (.refused (receipt 2 [2] final)), (.nil, final)) := by rfl

/-- Post-reentry continuation uses the checked attempt result and ordered answer event. -/
theorem reentered_edge :
    let history := [request other, .reentered (.revert [])]
    let child := Config.of 10 (.environment [2] [] 0 false) (.nil, events history)
    let final := funded (events (history ++ [request target]))
    EnvironmentEdge (source 2) (program 2) none (root 11 2) child ∧
      child.Refused (source 2) (program 2) none (receipt 2 [2] final) := by
  refine ⟨.reentered 10 [] [] 0 false other sender (word 0) input false (.revert [])
    initial initial (.nil, events [request other]) (.nil, events [request other])
    (.nil, events [request other, .reentered (.revert [])]) FundsControls.initial
    rfl rfl rfl rfl rfl, ?_⟩
  rfl

/-- The exported general theorem composes with each concrete refused child. -/
theorem propagation_controls :
    (root 10 0).Refused (source 0) (program 0) none
      (receipt 0 [] (funded (events [request target]))) ∧
    (root 11 1).Refused (source 1) (program 1) none
      (receipt 1 [0] (funded (funded (events [.credit target (word 0), request target])))) ∧
    (root 11 2).Refused (source 2) (program 2) none
      (receipt 2 [2] (funded (events [request other, .reentered (.revert []), request target]))) := by
  exact ⟨Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment.refused
      entry_edge.1 entry_edge.2,
    Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment.refused
      credit_edge.1 credit_edge.2,
    Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment.refused
      reentered_edge.1 reentered_edge.2⟩

/-- Finite exhaustion remains an ordinary source timeout, with the original state. -/
theorem exhausted : (root 0 0).run (source 0) (program 0) none =
    (.error (.source .timeout), initial) := by rfl

/-- The first reentry's ordinary rejection is not an assumption refusal. -/
theorem rejected_attempt :
    (environmentAttempt (source 2) (program 2) none 10 [] [] 0 false other sender
      (word 0) input false).run (.nil, events [request other]) =
      (.ok (.revert []), (.nil, events [request other])) := by rfl

/-- info: 'Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment.refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment.refused
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment.propagation_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms propagation_controls
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment.rejected_attempt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms rejected_attempt
/-- info: 'Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment.exhausted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms exhausted

end Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Environment
