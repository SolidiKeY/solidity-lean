import Solidity.Backend.Passes.Bytes.FullMachine.Checked

/-! Infinite checked execution and its exact finite-prefix characterization. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

theorem runFor_one {S O : Type} (next : S → Option (S × Option O)) (s : S) :
    runFor next 1 s = next s := by
  cases h : next s with
  | none => simp only [runFor, h, Option.bind_none]
  | some result =>
      obtain ⟨t, outcome⟩ := result
      cases outcome <;> simp only [runFor, h, Option.bind_some, resume]

theorem runFor_trace {S O : Type} (next : S → Option (S × Option O))
    (trace : Nat → S) (steps : ∀ n, next (trace n) = some (trace (n + 1), none))
    (n k : Nat) : runFor next n (trace k) = some (trace (k + n), none) := by
  induction n generalizing k with
  | zero => simp only [runFor, Nat.add_zero]
  | succ n ih =>
      simp only [runFor, steps, Option.bind_some, resume, ih]
      rw [show k + 1 + n = k + (n + 1) by omega]

/-- Arbitrarily long continuing prefixes characterize an actual infinite trace.
No bounded run is itself classified as divergence. -/
theorem diverges_iff_prefixes (code : List UInt8) (s : State) :
    Diverges code s ↔ ∀ n, ∃ t, checkedAdvance n code s = some (t, none) := by
  constructor
  · rintro ⟨trace, initial, steps⟩ n
    refine ⟨trace n, ?_⟩
    simpa only [initial, Nat.zero_add] using runFor_trace (checkedStep code) trace steps n 0
  · intro prefixes
    let trace : Nat → State := fun n => Classical.choose (prefixes n)
    have runs (n : Nat) : checkedAdvance n code s = some (trace n, none) :=
      Classical.choose_spec (prefixes n)
    refine ⟨trace, ?_, ?_⟩
    · have h := runs 0
      simp only [checkedAdvance, runFor, Option.some.injEq, Prod.mk.injEq, and_true] at h
      exact h.symm
    · intro n
      have h := runs (n + 1)
      rw [checkedAdvance_add, runs n] at h
      simpa only [Option.bind_some, resume, checkedAdvance, runFor_one] using h

/-- A finite observed exit is preserved under every larger instruction budget. -/
theorem checkedAdvance_exit_stable (code : List UInt8) (s t : State)
    (n m : Nat) (outcome : Exit)
    (halt : checkedAdvance n code s = some (t, some outcome)) :
    checkedAdvance (n + m) code s = some (t, some outcome) := by
  rw [checkedAdvance_add, halt]
  rfl

/-- Finite faults and completed outcomes both exclude divergence. -/
theorem not_diverges_of_exit (code : List UInt8) (s t : State)
    (n : Nat) (outcome : Exit)
    (halt : checkedAdvance n code s = some (t, some outcome)) : ¬ Diverges code s := by
  intro diverges
  obtain ⟨u, h⟩ := (diverges_iff_prefixes code s).mp diverges n
  rw [halt] at h
  cases h

/-- Coverage refusal is neither a finite completed outcome nor divergence. -/
theorem not_diverges_of_refusal (code : List UInt8) (s : State) (n : Nat)
    (refused : checkedAdvance n code s = none) : ¬ Diverges code s := by
  intro diverges
  obtain ⟨u, h⟩ := (diverges_iff_prefixes code s).mp diverges n
  rw [refused] at h
  cases h

#print axioms runFor_one
#print axioms runFor_trace
#print axioms diverges_iff_prefixes
#print axioms checkedAdvance_exit_stable
#print axioms not_diverges_of_exit
#print axioms not_diverges_of_refusal

end Solidity.Backend.Passes.Bytes.FullMachine.V2
