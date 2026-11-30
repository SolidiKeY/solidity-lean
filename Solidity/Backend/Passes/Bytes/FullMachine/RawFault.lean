import Solidity.Backend.Passes.Bytes.FullMachine.CheckedDivergence

/-! Actual finite checked faults along raw continuing execution. Overflow is
not merely failure to produce an infinite trace: it produces the existing
finite fault observation. No instruction budget is called divergence. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- On a raw continuing step, checking can only continue or fault at capacity.
The existing policy retains the pre-instruction diagnostic state on overflow. -/
theorem checkedStep_of_raw_continuing (code : List UInt8) (s t : State)
    (actual : step code s = some (t, none)) :
    checkedStep code s =
      if s.data.stack.length ≤ 1024 ∧ t.data.stack.length ≤ 1024 then
        some (t, none) else some (s, some .fault) := by
  cases fetched : Creation.fetch (code.drop s.pc) with
  | none => simp only [step, fetched, Option.bind_none, reduceCtorEq] at actual
  | some decoded =>
    obtain ⟨i, rest⟩ := decoded
    have raw : effect code i s = some (t, none) := by
      simpa only [step, fetched, Option.bind_some] using actual
    obtain ⟨support, nonstop⟩ := effect_continuing_supported code i s t raw
    have inside : s.pc < code.length := by
      by_cases inside : s.pc < code.length
      · exact inside
      have empty : code.drop s.pc = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [empty] at fetched
      cases fetched
    rw [checkedStep_fetch code s i rest inside fetched]
    by_cases pre : s.data.stack.length ≤ 1024
    · by_cases post : t.data.stack.length ≤ 1024
      · simpa only [pre, post, and_self, ↓reduceIte] using
          checkedEffect_of_effect code i s t none support nonstop pre post raw
      · simp only [checkedEffect, support, pre, nonstop, ↓reduceIte, raw,
          checkedResult, post, true_and]
    · simp only [checkedEffect, support, pre, ↓reduceIte, false_and]

/-- A raw continuing finite trace either remains the same checked continuation
or has already produced a finite fault. Completed outcomes and refusal cannot
appear on that raw prefix. -/
theorem checkedAdvance_of_raw_continuing (code : List UInt8) (n : Nat) (s t : State)
    (actual : advance n code s = some (t, none)) :
    checkedAdvance n code s = some (t, none) ∨
      ∃ u, checkedAdvance n code s = some (u, some .fault) := by
  induction n generalizing s with
  | zero => cases actual; exact .inl rfl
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
        have checked := checkedStep_of_raw_continuing code s u first
        by_cases fits : s.data.stack.length ≤ 1024 ∧ u.data.stack.length ≤ 1024
        · simp only [fits, ↓reduceIte] at checked
          rcases ih u tail with continued | ⟨v, faulted⟩
          · left
            simpa only [checkedAdvance, runFor, checked, Option.bind_some, resume] using continued
          · right
            exact ⟨v, by simpa only [checkedAdvance, runFor, checked,
              Option.bind_some, resume] using faulted⟩
        · simp only [fits, ↓reduceIte] at checked
          right
          exact ⟨s, by simp only [checkedAdvance, runFor, checked, Option.bind_some, resume]⟩

/-- In the unbounded raw-continuation case, checked nondivergence is exactly
an actual finite fault, not a timeout or a coverage refusal. -/
theorem raw_forever_not_diverges_iff_fault (code : List UInt8) (s : State)
    (raw : ContinuesForever code s) :
    ¬ Diverges code s ↔ ∃ n t, checkedAdvance n code s = some (t, some .fault) := by
  classical
  constructor
  · intro absent
    apply Classical.byContradiction
    intro noFault
    apply absent
    apply (diverges_iff_prefixes code s).mpr
    intro n
    obtain ⟨t, actual⟩ := raw n
    rcases checkedAdvance_of_raw_continuing code n s t actual with continued | ⟨u, faulted⟩
    · exact ⟨t, continued⟩
    · exact False.elim (noFault ⟨n, u, faulted⟩)
  · rintro ⟨n, t, faulted⟩
    exact not_diverges_of_exit code s t n .fault faulted

/-- Both directions connect the reached raw overflow to a finite checked fault.
No claim identifies the fault diagnostic state with transaction rollback. -/
theorem raw_forever_fault_iff_overflow (code : List UInt8) (s : State)
    (raw : ContinuesForever code s) :
    (∃ n t, checkedAdvance n code s = some (t, some .fault)) ↔
      ∃ n t, advance n code s = some (t, none) ∧ 1024 < t.data.stack.length :=
  (raw_forever_not_diverges_iff_fault code s raw).symm.trans
    (raw_forever_not_diverges_iff_overflow code s raw)

#print axioms checkedStep_of_raw_continuing
#print axioms checkedAdvance_of_raw_continuing
#print axioms raw_forever_not_diverges_iff_fault
#print axioms raw_forever_fault_iff_overflow

end Solidity.Backend.Passes.Bytes.FullMachine.V2
