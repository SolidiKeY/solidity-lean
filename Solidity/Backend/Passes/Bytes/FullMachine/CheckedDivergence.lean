import Solidity.Backend.Passes.Bytes.FullMachine.CheckedTrace

/-! Exact raw/checked infinite-execution compatibility. Every reached full
state is retained, including the entry boundary. These are gasless model
characterizations, not new compiler-domain or source-divergence premises. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- The same infinite full-state trace witnesses both interpretations exactly
when every reached stack fits. No periodicity or fuel-exhaustion claim is used. -/
theorem diverges_iff_raw_trace (code : List UInt8) (s : State) :
    Diverges code s ↔ ∃ trace : Nat → State, trace 0 = s ∧
      ∀ n, step code (trace n) = some (trace (n + 1), none) ∧
        (trace n).data.stack.length ≤ 1024 := by
  constructor
  · rintro ⟨trace, initial, steps⟩
    refine ⟨trace, initial, ?_⟩
    intro n
    have reached := (checkedStep_continuing_iff code _ _).mp (steps n)
    exact ⟨reached.1, reached.2.1⟩
  · rintro ⟨trace, initial, steps⟩
    refine ⟨trace, initial, ?_⟩
    intro n
    exact (checkedStep_continuing_iff code _ _).mpr
      ⟨(steps n).1, (steps n).2, (steps (n + 1)).2⟩

/-- Unbounded raw continuation is checked divergence iff every reached raw
prefix fits capacity. Prefix zero is included and cannot be omitted. -/
theorem diverges_iff_bounded_raw (code : List UInt8) (s : State) :
    Diverges code s ↔ ContinuesForever code s ∧
      ∀ n t, advance n code s = some (t, none) →
        t.data.stack.length ≤ 1024 := by
  constructor
  · intro infinite
    have prefixes := (diverges_iff_prefixes code s).mp infinite
    refine ⟨?_, ?_⟩
    · intro n
      obtain ⟨t, actual⟩ := prefixes n
      exact ⟨t, (raw_of_checkedAdvance code n s t actual).1⟩
    · intro n t reached
      obtain ⟨u, longer⟩ := prefixes (n + 1)
      have bounds := ((checkedAdvance_continuing_iff code (n + 1) s u (by omega)).mp longer).2
      exact bounds n (by omega) t reached
  · rintro ⟨raw, bounds⟩
    apply (diverges_iff_prefixes code s).mpr
    intro n
    obtain ⟨t, actual⟩ := raw n
    exact ⟨t, checkedAdvance_of_bounded_raw code n s t actual
      (fun k _ u reached => bounds k u reached)⟩

/-- Under actual unbounded raw continuation, failure to diverge after checking
is exactly a reached overflow. This does not classify finite raw exits/refusals
or assert the budget/state of an observed checked fault. -/
theorem raw_forever_not_diverges_iff_overflow (code : List UInt8) (s : State)
    (raw : ContinuesForever code s) :
    ¬ Diverges code s ↔ ∃ n t, advance n code s = some (t, none) ∧
      1024 < t.data.stack.length := by
  classical
  rw [diverges_iff_bounded_raw]
  constructor
  · intro absent
    apply Classical.byContradiction
    intro noOverflow
    apply absent
    refine ⟨raw, ?_⟩
    intro n t reached
    apply Classical.byContradiction
    intro large
    exact noOverflow ⟨n, t, reached, by omega⟩
  · rintro ⟨n, t, reached, large⟩ ⟨_, bounds⟩
    have cap := bounds n t reached
    omega

#print axioms diverges_iff_raw_trace
#print axioms diverges_iff_bounded_raw
#print axioms raw_forever_not_diverges_iff_overflow

end Solidity.Backend.Passes.Bytes.FullMachine.V2
