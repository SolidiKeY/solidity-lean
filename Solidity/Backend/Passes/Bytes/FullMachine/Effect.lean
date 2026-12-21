import Solidity.Backend.Passes.Bytes.FullMachine.Memory
import Solidity.Backend.LabelExec.Fragment
import Solidity.Backend.Passes.Bytes.FullMachine.TerminalTransport

/-!
# Raw full-state byte-step composition

Dispatch reuses the existing instruction components and actual byte fetch.
The fallback control component may refuse unsupported instructions. Outer
`none` is intentionally unclassified: this is not the reviewed global fault,
stack-capacity, STOP/end-PC or transaction-rollback policy. Terminal observations
retain their entire payload and reached state before transaction completion.
Their advanced PC is a raw next cursor, not an observable halt-PC policy.
Memory-run arithmetic/PUSH overlap with the scalar dispatcher still requires
compatibility proofs before lifting whole memory runs to dispatched traces.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

inductive Component where
  | control | memory | storage | terminal
  deriving DecidableEq

/-- Classify before execution; never retry another evaluator after refusal. -/
def component : Instr → Component
  | .op .MLOAD | .op .MSTORE | .op .MSTORE8 | .op .KECCAK256 |
    .op .ADDRESS | .op .CALLER | .op .CALLVALUE | .op .TIMESTAMP |
    .op .BALANCE | .op .SELFBALANCE => .memory
  | .op .SLOAD | .op .SSTORE => .storage
  | .op .RETURN | .op .REVERT => .terminal
  | _ => .control

def storageEffect (i : Instr) (s : State) : Option State :=
  (storageStep i s.data.stack s.storage).map fun result =>
    { s with
      pc := s.pc + i.size
      data := { s.data with stack := result.1 }
      storage := result.2 }

def terminalEffect (i : Instr) (s : State) :
    Option (State × Option Roadmap.Outcome) :=
  (terminalStep i s.data).map fun result =>
    (s.withData i.size result.1, result.2)

/-- A component result carries either continuation or its complete observation. -/
def effect (code : List UInt8) (i : Instr) (s : State) :
    Option (State × Option Roadmap.Outcome) :=
  match component i with
  | .control => (liftControl (LabelExec.effect code i) s).map fun t => (t, none)
  | .memory => (memoryStep i s).map fun t => (t, none)
  | .storage => (storageEffect i s).map fun t => (t, none)
  | .terminal => terminalEffect i s

def step (code : List UInt8) (s : State) : Option (State × Option Roadmap.Outcome) :=
  (Creation.fetch (code.drop s.pc)).bind fun (i, _) => effect code i s

/-- Fetch is independent of any source result or desired target observation. -/
theorem step_fetch (code : List UInt8) (s : State) (i : Instr) (rest : List UInt8)
    (fetch : Creation.fetch (code.drop s.pc) = some (i, rest)) :
    step code s = effect code i s := by
  simp only [step, fetch, Option.bind_some]

private theorem continuation_iff (r : Option State) (t : State) :
    r.map (fun s => (s, (none : Option Roadmap.Outcome))) = some (t, none) ↔
      r = some t := by
  cases r <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, and_true, reduceCtorEq]

/-- Exact v1 compatibility for the component, including every retained field. -/
theorem effect_control_iff (code : List UInt8) (i : Instr) (s : State)
    (t : LabelExec.State) (kind : component i = .control) :
    effect code i s = some (s.withControl t, none) ↔
      LabelExec.effect code i s.control = some t := by
  simp only [effect, kind]
  rw [continuation_iff, liftControl_some_iff]

theorem effect_memory_iff (code : List UInt8) (i : Instr) (s : State)
    (t : NumericSlice) (kind : component i = .memory) :
    effect code i s = some (s.withData i.size t, none) ↔
      Environment.LoadV2.step s.frame i s.data.toEnvironment = some t.toEnvironment := by
  simp only [effect, kind]
  rw [continuation_iff, memoryStep_iff]

theorem effect_storage_iff (code : List UInt8) (i : Instr) (s t : State)
    (kind : component i = .storage) :
    effect code i s = some (t, none) ↔ storageEffect i s = some t := by
  simp only [effect, kind]
  exact continuation_iff _ _

theorem effect_terminal (code : List UInt8) (i : Instr) (s : State)
    (kind : component i = .terminal) : effect code i s = terminalEffect i s := by
  simp only [effect, kind]

/-- Every instruction with a v1 scalar/stack arity selects that same component. -/
theorem component_of_arity (i : Instr) (row : (LabelExec.arity i).isSome = true) :
    component i = .control := by
  cases i with
  | push width value => rfl
  | op opcode => cases opcode <;> first | rfl | cases row

theorem step_control_iff (code : List UInt8) (s : State) (i : Instr)
    (rest : List UInt8) (t : LabelExec.State)
    (fetch : Creation.fetch (code.drop s.pc) = some (i, rest))
    (kind : component i = .control) :
    step code s = some (s.withControl t, none) ↔
      LabelExec.step code s.control = some t := by
  rw [step_fetch code s i rest fetch]
  simpa only [LabelExec.step, State.control, fetch, Option.bind_some] using
    effect_control_iff code i s t kind

#print axioms step_fetch
#print axioms effect_control_iff
#print axioms effect_memory_iff
#print axioms effect_storage_iff
#print axioms effect_terminal
#print axioms component_of_arity
#print axioms step_control_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
