import Solidity.Backend.Passes.Bytes.FullMachine.Coverage
import Solidity.Backend.Selection.ExecutionTrace

/-! Lift existing safe v1 byte traces, including jumps and loop prefixes, into
checked full-state execution. No fetch, support or capacity premise is added to
Safe: each is derived from its actual v1 execution and reached boundaries. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Every successful v1 effect belongs to the preserved control component. -/
theorem v1_effect_supported (code : List UInt8) (i : Instr) (s t : LabelExec.State)
    (actual : LabelExec.effect code i s = some t) :
    component i = .control ∧ supported i = true ∧ i ≠ .op .STOP := by
  cases i with
  | push n imm => exact ⟨rfl, rfl, by intro h; cases h⟩
  | op o =>
      cases o
      case STOP => cases actual
      all_goals first
      | exact ⟨rfl, rfl, by intro h; cases h⟩
      | cases actual

/-- Actual v1 success supplies the decoded instruction and in-bounds byte PC. -/
theorem checkedStep_of_v1 (code : List UInt8) (s : State) (t : LabelExec.State)
    (actual : LabelExec.step code s.control = some t)
    (pre : s.data.stack.length ≤ 1024) (post : t.stack.length ≤ 1024) :
    checkedStep code s = some (s.withControl t, none) := by
  cases fetch : Creation.fetch (code.drop s.pc) with
  | none => simp only [LabelExec.step, State.control, fetch, Option.bind_none, reduceCtorEq] at actual
  | some decoded =>
      obtain ⟨i, rest⟩ := decoded
      have effect : LabelExec.effect code i s.control = some t := by
        simpa only [LabelExec.step, State.control, fetch, Option.bind_some] using actual
      obtain ⟨kind, support, nonstop⟩ := v1_effect_supported code i s.control t effect
      have inside : s.pc < code.length := by
        by_cases inside : s.pc < code.length
        · exact inside
        have empty : code.drop s.pc = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [empty] at fetch
        cases fetch
      exact (checkedStep_control_iff code s i rest t inside fetch kind support nonstop pre).mpr
        ⟨actual, post⟩

private theorem safe_entry (code : List UInt8) (count : Nat) (s t : LabelExec.State)
    (safe : Selection.ExecutionTrace.Safe code count s t) : s.stack.length ≤ 1024 := by
  obtain ⟨u, actual, bound⟩ := safe.2 0 (Nat.zero_le _)
  cases actual
  exact bound

/-- Safe v1 traces retain arbitrary memory, storage and environment exactly. -/
theorem checkedAdvance_of_safe (code : List UInt8) (count : Nat) (s : State)
    (t : LabelExec.State) (safe : Selection.ExecutionTrace.Safe code count s.control t) :
    checkedAdvance count code s = some (s.withControl t, none) := by
  induction count generalizing s with
  | zero =>
      have actual := safe.1
      simp only [LabelExec.advance, Option.some.injEq] at actual
      rw [← actual, State.withControl_control]
      rfl
  | succ count ih =>
      cases first : LabelExec.step code s.control with
      | none =>
          have actual := safe.1
          simp only [LabelExec.advance, first, Option.bind_none, reduceCtorEq] at actual
      | some middle =>
          have rest : Selection.ExecutionTrace.Safe code count middle t := by
            refine ⟨?_, ?_⟩
            · simpa only [LabelExec.advance, first, Option.bind_some] using safe.1
            · intro k within
              obtain ⟨u, actual, bound⟩ := safe.2 (k + 1) (by omega)
              exact ⟨u, by simpa only [LabelExec.advance, first, Option.bind_some] using actual, bound⟩
          have firstChecked := checkedStep_of_v1 code s middle first
            (safe_entry code (count + 1) s.control t safe) (safe_entry code count middle t rest)
          have tail := ih (s.withControl middle) (by
            simpa only [State.control_withControl] using rest)
          simp only [checkedAdvance, runFor, firstChecked, Option.bind_some, resume]
          simpa only [checkedAdvance, State.withControl_withControl] using tail

#print axioms v1_effect_supported
#print axioms checkedStep_of_v1
#print axioms checkedAdvance_of_safe

end Solidity.Backend.Passes.Bytes.FullMachine.V2
