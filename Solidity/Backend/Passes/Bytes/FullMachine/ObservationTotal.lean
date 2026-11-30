import Solidity.Backend.Passes.Bytes.FullMachine.Observation

/-! Exhaustiveness of the approved independent observation relation. This is
classical existence, not a terminating decision procedure or compiler correctness. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Every byte program has a finite exit, actual divergence or coverage refusal.
No intermediate continuation or exhausted finite budget is made an observation. -/
theorem observesBytes_exists (bytes : List UInt8) (initial : State) :
    ∃ observation, ObservesBytes bytes initial observation := by
  classical
  by_cases refused : ∃ n, checkedAdvance n bytes initial = none
  · exact ⟨.refused, refused⟩
  by_cases finite : ∃ final exit n,
      checkedAdvance n bytes initial = some (final, some exit)
  · obtain ⟨final, exit, n, run⟩ := finite
    exact ⟨.finite final exit, n, run⟩
  refine ⟨.diverges, (diverges_iff_prefixes bytes initial).mpr ?_⟩
  intro n
  cases run : checkedAdvance n bytes initial with
  | none => exact False.elim (refused ⟨n, run⟩)
  | some result =>
    obtain ⟨final, exit⟩ := result
    cases exit with
    | none => exact ⟨final, rfl⟩
    | some exit => exact False.elim (finite ⟨final, exit, n, run⟩)

/-- Totality and uniqueness refer to the unchanged independent byte semantics. -/
theorem observesBytes_exactly_one (bytes : List UInt8) (initial : State) :
    ∃ observation, ObservesBytes bytes initial observation ∧
      ∀ other, ObservesBytes bytes initial other → other = observation := by
  obtain ⟨observation, actual⟩ := observesBytes_exists bytes initial
  exact ⟨observation, actual, fun other h =>
    observesBytes_unique bytes initial other observation h actual⟩

#print axioms observesBytes_exists
#print axioms observesBytes_exactly_one

end Solidity.Backend.Passes.Bytes.FullMachine.V2
