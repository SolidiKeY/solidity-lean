import Solidity.Backend.Passes.Bytes.FullMachine.RawRun

/-!
# Checked execution over the independent full-state effects

Support is classified before execution. Unsupported instructions and decoder
coverage gaps remain refusal; failure of a supported effect is a finite fault.
The stack limit is checked before and after every reached supported instruction.
STOP and falling off code return empty data. Terminal results retain reached
state for correspondence proofs, not transaction-committed rollback state.
Faults retain the pre-instruction state, including post-stack overflow; this
is diagnostic context, not a claim about committed rollback state.
This gasless model does not identify budget exhaustion with divergence.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

inductive Exit where
  | completed (outcome : Roadmap.Outcome)
  | fault
  deriving DecidableEq, Repr

/-- Reuse the numeric support table and the disjoint component classifier. -/
def supported (i : Instr) : Bool :=
  match i with
  | .op .STOP | .op .JUMP | .op .JUMPI | .op .JUMPDEST => true
  | _ => component i != .control || (LabelExec.arity i).isSome

/-- Preserve the entire raw observation, checking the reached stack boundary. -/
def checkedResult (initial : State) :
    Option (State × Option Roadmap.Outcome) → Option (State × Option Exit)
  | none => some (initial, some .fault)
  | some (s, result) =>
      if s.data.stack.length ≤ 1024 then
        some (s, result.map Exit.completed)
      else some (initial, some .fault)

/-- Refusal does not fall through to another instruction evaluator. -/
def checkedEffect (code : List UInt8) (i : Instr) (s : State) :
    Option (State × Option Exit) :=
  if supported i then
    if s.data.stack.length ≤ 1024 then
      if i = .op .STOP then some (s, some (.completed (.success [])))
      else checkedResult s (effect code i s)
    else some (s, some .fault)
  else none

/-- The end-of-code rule uses the same empty-return and capacity policy as STOP. -/
def checkedStep (code : List UInt8) (s : State) : Option (State × Option Exit) :=
  if code.length ≤ s.pc then checkedEffect code (.op .STOP) s
  else (Creation.fetch (code.drop s.pc)).bind fun (i, _) => checkedEffect code i s

/-- The generic iterator retains early exits and distinguishes zero budget. -/
def checkedAdvance (n : Nat) (code : List UInt8) (s : State) :=
  runFor (checkedStep code) n s

/-- Actual infinite execution, not an exhausted finite instruction budget. -/
def Diverges (code : List UInt8) (s : State) : Prop :=
  ∃ trace : Nat → State, trace 0 = s ∧
    ∀ n, checkedStep code (trace n) = some (trace (n + 1), none)

/-- Exact nonfault correspondence, including full terminal payloads. -/
theorem checkedResult_iff (s t : State) (r : Option (State × Option Roadmap.Outcome))
    (outcome : Option Roadmap.Outcome) :
    checkedResult s r = some (t, outcome.map Exit.completed) ↔
      r = some (t, outcome) ∧ t.data.stack.length ≤ 1024 := by
  cases r with
  | none => cases outcome <;> simp [checkedResult]
  | some result =>
      obtain ⟨u, result⟩ := result
      by_cases cap : u.data.stack.length ≤ 1024
      · cases result <;> cases outcome <;> simp [checkedResult, cap] <;> grind
      · cases result <;> cases outcome <;> simp [checkedResult, cap] <;> grind

theorem checkedEffect_iff (code : List UInt8) (i : Instr) (s t : State)
    (outcome : Option Roadmap.Outcome) (h : supported i = true)
    (nonstop : i ≠ .op .STOP) (pre : s.data.stack.length ≤ 1024) :
    checkedEffect code i s = some (t, outcome.map Exit.completed) ↔
      effect code i s = some (t, outcome) ∧ t.data.stack.length ≤ 1024 := by
  simp only [checkedEffect, h, pre, nonstop, ↓reduceIte]
  exact checkedResult_iff s t _ outcome

theorem checkedEffect_unsupported (code : List UInt8) (i : Instr) (s : State)
    (h : supported i = false) : checkedEffect code i s = none := by
  simp only [checkedEffect, h, Bool.false_eq_true, ↓reduceIte]

theorem checkedEffect_overflow (code : List UInt8) (i : Instr) (s : State)
    (h : supported i = true) (large : ¬ s.data.stack.length ≤ 1024) :
    checkedEffect code i s = some (s, some .fault) := by
  simp only [checkedEffect, h, ↓reduceIte, large]

/-- Successful raw effects embed exactly when both stack boundaries fit. -/
theorem checkedEffect_of_effect (code : List UInt8) (i : Instr) (s t : State)
    (outcome : Option Roadmap.Outcome) (h : supported i = true)
    (nonstop : i ≠ .op .STOP) (pre : s.data.stack.length ≤ 1024)
    (post : t.data.stack.length ≤ 1024)
    (raw : effect code i s = some (t, outcome)) :
    checkedEffect code i s = some (t, outcome.map Exit.completed) := by
  simp only [checkedEffect, h, pre, nonstop, ↓reduceIte, raw, checkedResult, post]

theorem checkedEffect_fault (code : List UInt8) (i : Instr) (s : State)
    (h : supported i = true) (nonstop : i ≠ .op .STOP)
    (pre : s.data.stack.length ≤ 1024) (raw : effect code i s = none) :
    checkedEffect code i s = some (s, some .fault) := by
  simp only [checkedEffect, h, pre, nonstop, ↓reduceIte, raw, checkedResult]

theorem checkedStep_end (code : List UInt8) (s : State)
    (endPC : code.length ≤ s.pc) (pre : s.data.stack.length ≤ 1024) :
    checkedStep code s = some (s, some (.completed (.success []))) := by
  simp only [checkedStep, endPC, ↓reduceIte, checkedEffect, supported, pre]

theorem checkedAdvance_add (n m : Nat) (code : List UInt8) (s : State) :
    checkedAdvance (n + m) code s =
      (checkedAdvance n code s).bind (resume (checkedAdvance m code)) :=
  runFor_add _ _ _ _

#print axioms checkedEffect_unsupported
#print axioms checkedEffect_overflow
#print axioms checkedResult_iff
#print axioms checkedEffect_iff
#print axioms checkedEffect_of_effect
#print axioms checkedEffect_fault
#print axioms checkedStep_end
#print axioms checkedAdvance_add

end Solidity.Backend.Passes.Bytes.FullMachine.V2
