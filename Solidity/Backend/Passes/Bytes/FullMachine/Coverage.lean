import Solidity.Backend.Passes.Bytes.FullMachine.Checked

/-! Exact refusal/fault boundaries and checked compatibility with v1 effects.
These do not change v1's unbounded semantics or infer capacity from acceptance.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

theorem checkedResult_ne_none (s : State)
    (r : Option (State × Option Roadmap.Outcome)) : checkedResult s r ≠ none := by
  cases r with
  | none => intro h; cases h
  | some result =>
      obtain ⟨t, outcome⟩ := result
      change (if t.data.stack.length ≤ 1024 then
        some (t, outcome.map Exit.completed) else some (s, some .fault)) ≠ none
      split <;> intro h <;> cases h

/-- Execution failure and a post-stack overflow are exactly the result faults. -/
theorem checkedResult_fault_iff (s : State)
    (r : Option (State × Option Roadmap.Outcome)) :
    checkedResult s r = some (s, some .fault) ↔
      r = none ∨ ∃ t outcome, r = some (t, outcome) ∧ ¬ t.data.stack.length ≤ 1024 := by
  cases r with
  | none => simp [checkedResult]
  | some result =>
      obtain ⟨t, outcome⟩ := result
      by_cases cap : t.data.stack.length ≤ 1024
      · cases outcome <;> simp [checkedResult, cap]
      · simp [checkedResult, cap]
        omega

/-- Supported instructions never turn dynamic failure into coverage refusal. -/
theorem checkedEffect_refuses_iff (code : List UInt8) (i : Instr) (s : State) :
    checkedEffect code i s = none ↔ supported i = false := by
  cases h : supported i with
  | false => simp only [checkedEffect, h, Bool.false_eq_true, ↓reduceIte]
  | true =>
      simp only [checkedEffect, h, ↓reduceIte, Bool.true_eq_false, iff_false]
      split
      · split
        · simp
        · exact checkedResult_ne_none _ _
      · simp

/-- Complete finite-fault boundary for every supported non-STOP instruction. -/
theorem checkedEffect_fault_iff (code : List UInt8) (i : Instr) (s : State)
    (support : supported i = true) (nonstop : i ≠ .op .STOP) :
    checkedEffect code i s = some (s, some .fault) ↔
      ¬ s.data.stack.length ≤ 1024 ∨ effect code i s = none ∨
        ∃ t outcome, effect code i s = some (t, outcome) ∧
          ¬ t.data.stack.length ≤ 1024 := by
  by_cases pre : s.data.stack.length ≤ 1024
  · simp only [checkedEffect, support, pre, nonstop, ↓reduceIte,
      not_true_eq_false, false_or]
    exact checkedResult_fault_iff _ _
  · simp [checkedEffect, support, pre]

theorem checkedStep_fetch (code : List UInt8) (s : State) (i : Instr)
    (rest : List UInt8) (inside : s.pc < code.length)
    (fetch : Creation.fetch (code.drop s.pc) = some (i, rest)) :
    checkedStep code s = checkedEffect code i s := by
  simp only [checkedStep, Nat.not_le_of_lt inside, ↓reduceIte, fetch, Option.bind_some]

/-- Decoder gaps remain refusal, separately from decoded unsupported opcodes. -/
theorem checkedStep_decode_refusal (code : List UInt8) (s : State)
    (inside : s.pc < code.length) (fetch : Creation.fetch (code.drop s.pc) = none) :
    checkedStep code s = none := by
  simp only [checkedStep, Nat.not_le_of_lt inside, ↓reduceIte, fetch, Option.bind_none]

theorem checkedStep_unsupported_iff (code : List UInt8) (s : State) (i : Instr)
    (rest : List UInt8) (inside : s.pc < code.length)
    (fetch : Creation.fetch (code.drop s.pc) = some (i, rest)) :
    checkedStep code s = none ↔ supported i = false := by
  rw [checkedStep_fetch code s i rest inside fetch]
  exact checkedEffect_refuses_iff _ _ _

/-- Exact v1 component bridge, retaining every non-control field and capacity. -/
theorem checkedEffect_control_iff (code : List UInt8) (i : Instr) (s : State)
    (t : LabelExec.State) (kind : component i = .control)
    (support : supported i = true) (nonstop : i ≠ .op .STOP)
    (pre : s.data.stack.length ≤ 1024) :
    checkedEffect code i s = some (s.withControl t, none) ↔
      LabelExec.effect code i s.control = some t ∧ t.stack.length ≤ 1024 := by
  have h := checkedEffect_iff code i s (s.withControl t) none support nonstop pre
  simp only [Option.map_none] at h
  rw [effect_control_iff code i s t kind] at h
  exact h

/-- The fetched bridge covers actual v1 control steps, including taken jumps. -/
theorem checkedStep_control_iff (code : List UInt8) (s : State) (i : Instr)
    (rest : List UInt8) (t : LabelExec.State) (inside : s.pc < code.length)
    (fetch : Creation.fetch (code.drop s.pc) = some (i, rest))
    (kind : component i = .control) (support : supported i = true)
    (nonstop : i ≠ .op .STOP) (pre : s.data.stack.length ≤ 1024) :
    checkedStep code s = some (s.withControl t, none) ↔
      LabelExec.step code s.control = some t ∧ t.stack.length ≤ 1024 := by
  rw [checkedStep_fetch code s i rest inside fetch]
  simpa only [LabelExec.step, State.control, fetch, Option.bind_some] using
    checkedEffect_control_iff code i s t kind support nonstop pre

#print axioms checkedResult_ne_none
#print axioms checkedResult_fault_iff
#print axioms checkedEffect_refuses_iff
#print axioms checkedEffect_fault_iff
#print axioms checkedStep_fetch
#print axioms checkedStep_decode_refusal
#print axioms checkedStep_unsupported_iff
#print axioms checkedEffect_control_iff
#print axioms checkedStep_control_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
