import Solidity.Backend.Passes.Bytes.FullMachine.V1Trace
import Solidity.Backend.Passes.Bytes.FullMachine.LoopTrace

/-! Exact raw/checked continuation correspondence for mixed full-state traces.
Capacity is characterized at every reached boundary, not assumed from compiler
acceptance. Zero steps perform no capacity check. No evaluator is duplicated. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

theorem effect_continuing_supported (code : List UInt8) (i : Instr) (s t : State)
    (actual : effect code i s = some (t, none)) :
    supported i = true ∧ i ≠ .op .STOP := by
  cases kind : component i with
  | control =>
    have raw := actual
    simp only [effect, kind, liftControl, Option.map_map] at raw
    obtain ⟨u, first, _⟩ := Option.map_eq_some_iff.mp raw
    exact (v1_effect_supported code i s.control u first).2
  | memory | storage | terminal =>
    cases i with
    | push width imm => cases kind
    | op opcode =>
      cases opcode <;> simp_all [component, supported]

/-- Checked continuation has exactly the raw effect and both capacity bounds. -/
theorem checkedStep_continuing_iff (code : List UInt8) (s t : State) :
    checkedStep code s = some (t, none) ↔
      step code s = some (t, none) ∧
      s.data.stack.length ≤ 1024 ∧ t.data.stack.length ≤ 1024 := by
  by_cases endPC : code.length ≤ s.pc
  · have empty : code.drop s.pc = [] := List.drop_eq_nil_iff.mpr endPC
    simp only [checkedStep, endPC, ↓reduceIte, checkedEffect, supported,
      step, empty, Creation.fetch, Option.bind_none]
    split <;> simp
  · cases fetched : Creation.fetch (code.drop s.pc) with
    | none => simp only [checkedStep, endPC, ↓reduceIte, step, fetched,
        Option.bind_none, reduceCtorEq, false_and]
    | some decoded =>
      obtain ⟨i, rest⟩ := decoded
      rw [checkedStep_fetch code s i rest (by omega) fetched, step_fetch code s i rest fetched]
      constructor
      · intro actual
        have h := actual
        unfold checkedEffect at h
        split at h
        next support =>
          split at h
          next pre =>
            split at h
            next => cases h
            next nonstop =>
              have result := (checkedResult_iff s t (effect code i s) none).mp h
              exact ⟨result.1, pre, result.2⟩
          next => cases h
        next => cases h
      · rintro ⟨raw, pre, post⟩
        obtain ⟨support, nonstop⟩ := effect_continuing_supported code i s t raw
        exact checkedEffect_of_effect code i s t none support nonstop pre post raw

/-- Reflect a continuing checked trace and its endpoint bounds into raw execution. -/
theorem raw_of_checkedAdvance (code : List UInt8) (n : Nat) (s t : State)
    (actual : checkedAdvance n code s = some (t, none)) :
    advance n code s = some (t, none) ∧
      (0 < n → s.data.stack.length ≤ 1024 ∧ t.data.stack.length ≤ 1024) := by
  induction n generalizing s with
  | zero => cases actual; exact ⟨rfl, by omega⟩
  | succ n ih =>
    cases first : checkedStep code s with
    | none => simp only [checkedAdvance, runFor, first, Option.bind_none, reduceCtorEq] at actual
    | some result =>
      obtain ⟨u, outcome⟩ := result
      cases outcome with
      | some outcome => simp only [checkedAdvance, runFor, first, Option.bind_some,
          resume, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at actual
      | none =>
        have tail : checkedAdvance n code u = some (t, none) := by
          simpa only [checkedAdvance, runFor, first, Option.bind_some, resume] using actual
        obtain ⟨raw, pre, post⟩ := (checkedStep_continuing_iff code s u).mp first
        obtain ⟨rest, bound⟩ := ih u tail
        refine ⟨?_, fun _ => ⟨pre, ?_⟩⟩
        · simpa only [advance, runFor, raw, Option.bind_some, resume] using rest
        · cases n with
          | zero => cases tail; exact post
          | succ n => exact (bound (by omega)).2

/-- Every reached raw boundary suffices, including transient intermediate peaks. -/
theorem checkedAdvance_of_bounded_raw (code : List UInt8) (n : Nat) (s t : State)
    (actual : advance n code s = some (t, none))
    (bounds : ∀ k ≤ n, ∀ u, advance k code s = some (u, none) →
      u.data.stack.length ≤ 1024) :
    checkedAdvance n code s = some (t, none) := by
  induction n generalizing s with
  | zero => cases actual; rfl
  | succ n ih =>
    cases first : step code s with
    | none => simp only [advance, runFor, first, Option.bind_none, reduceCtorEq] at actual
    | some result =>
      obtain ⟨u, outcome⟩ := result
      cases outcome with
      | some outcome => simp only [advance, runFor, first, Option.bind_some,
          resume, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at actual
      | none =>
        have tail : advance n code u = some (t, none) := by
          simpa only [advance, runFor, first, Option.bind_some, resume] using actual
        have pre := bounds 0 (by omega) s rfl
        have post := bounds 1 (by omega) u (by simpa only [advance, runFor_one] using first)
        have checked := (checkedStep_continuing_iff code s u).mpr ⟨first, pre, post⟩
        have rest := ih u tail (by
          intro k within v reached
          apply bounds (k + 1) (by omega) v
          simpa only [advance, runFor, first, Option.bind_some, resume] using reached)
        simpa only [checkedAdvance, runFor, checked, Option.bind_some, resume] using rest

/-- Positive traces agree in both directions exactly at all reached capacities.
This is a model characterization, not an added compiler-domain requirement. -/
theorem checkedAdvance_continuing_iff (code : List UInt8) (n : Nat) (s t : State)
    (positive : 0 < n) :
    checkedAdvance n code s = some (t, none) ↔
      advance n code s = some (t, none) ∧
      ∀ k ≤ n, ∀ u, advance k code s = some (u, none) →
        u.data.stack.length ≤ 1024 := by
  constructor
  · intro actual
    obtain ⟨raw, endpoints⟩ := raw_of_checkedAdvance code n s t actual
    refine ⟨raw, ?_⟩
    intro k within u reached
    cases k with
    | zero => cases reached; exact (endpoints positive).1
    | succ k =>
      have split : n = (k + 1) + (n - (k + 1)) := by omega
      have longer := actual
      rw [split] at longer
      obtain ⟨v, prefixRun⟩ := checkedAdvance_prefix code s t (k + 1) (n - (k + 1)) longer
      obtain ⟨prefixRaw, bound⟩ := raw_of_checkedAdvance code (k + 1) s v prefixRun
      rw [reached] at prefixRaw
      cases prefixRaw
      exact (bound (by omega)).2
  · rintro ⟨actual, bounds⟩
    exact checkedAdvance_of_bounded_raw code n s t actual bounds

#print axioms effect_continuing_supported
#print axioms checkedStep_continuing_iff
#print axioms raw_of_checkedAdvance
#print axioms checkedAdvance_of_bounded_raw
#print axioms checkedAdvance_continuing_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
