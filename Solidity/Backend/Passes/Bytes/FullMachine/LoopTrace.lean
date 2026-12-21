import Solidity.Backend.Passes.Bytes.FullMachine.Trace

/-! Iteration composition for full-state loops. Successive iteration states
may differ in memory or storage; no whole-machine periodicity is assumed.
Divergence is the existing actual infinite trace, never budget exhaustion. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- A continuing longer run supplies every shorter continuing prefix. -/
theorem checkedAdvance_prefix (code : List UInt8) (s t : State) (n m : Nat)
    (actual : checkedAdvance (n + m) code s = some (t, none)) :
    ∃ u, checkedAdvance n code s = some (u, none) := by
  rw [checkedAdvance_add] at actual
  cases first : checkedAdvance n code s with
  | none => simp only [first, Option.bind_none, reduceCtorEq] at actual
  | some result =>
    obtain ⟨u, outcome⟩ := result
    cases outcome with
    | none => exact ⟨u, rfl⟩
    | some outcome =>
      simp only [first, Option.bind_some, resume, Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq, and_false] at actual

/-- Compose independently established iteration executions without copying an evaluator. -/
theorem checkedAdvance_blocks (code : List UInt8) (states : Nat → State) (width : Nat)
    (blocks : ∀ k, checkedAdvance width code (states k) = some (states (k + 1), none))
    (count : Nat) :
    checkedAdvance (count * width) code (states 0) = some (states count, none) := by
  induction count with
  | zero => simp only [Nat.zero_mul, checkedAdvance, runFor]
  | succ count ih =>
    rw [Nat.succ_mul, checkedAdvance_add, ih]
    simpa only [Option.bind_some, resume] using blocks count

/-- Positive-length iterations imply actual divergence even with changing full state. -/
theorem diverges_of_blocks (code : List UInt8) (states : Nat → State) (width : Nat)
    (positive : 0 < width)
    (blocks : ∀ k, checkedAdvance width code (states k) = some (states (k + 1), none)) :
    Diverges code (states 0) := by
  apply (diverges_iff_prefixes code (states 0)).mpr
  intro n
  have bound : n ≤ n * width := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (Nat.succ_le_of_lt positive)
  have actual := checkedAdvance_blocks code states width blocks n
  have split : n * width = n + (n * width - n) := by omega
  rw [split] at actual
  exact checkedAdvance_prefix code (states 0) (states n) n (n * width - n) actual

/-- Grouping a genuine infinite trace into positive blocks loses no observations. -/
theorem diverges_iff_blocks (code : List UInt8) (s : State) (width : Nat)
    (positive : 0 < width) :
    Diverges code s ↔ ∃ states : Nat → State, states 0 = s ∧
      ∀ k, checkedAdvance width code (states k) = some (states (k + 1), none) := by
  constructor
  · rintro ⟨trace, initial, steps⟩
    refine ⟨fun k => trace (k * width), ?_, ?_⟩
    · simpa only [Nat.zero_mul] using initial
    · intro k
      simpa only [checkedAdvance, Nat.add_mul, Nat.one_mul] using
        runFor_trace (checkedStep code) trace steps width (k * width)
  · rintro ⟨states, initial, blocks⟩
    rw [← initial]
    exact diverges_of_blocks code states width positive blocks

/-- Any finite executed prefix may lead into those state-changing iterations. -/
theorem diverges_of_prefix_blocks (code : List UInt8) (s : State)
    (states : Nat → State) (entryCount width : Nat)
    (entry : checkedAdvance entryCount code s = some (states 0, none))
    (positive : 0 < width)
    (blocks : ∀ k, checkedAdvance width code (states k) = some (states (k + 1), none)) :
    Diverges code s := by
  have loop := (diverges_iff_prefixes code (states 0)).mp
    (diverges_of_blocks code states width positive blocks)
  apply (diverges_iff_prefixes code s).mpr
  intro n
  obtain ⟨t, continued⟩ := loop n
  have combined : checkedAdvance (entryCount + n) code s = some (t, none) := by
    rw [checkedAdvance_add, entry]
    exact continued
  rw [Nat.add_comm entryCount n] at combined
  exact checkedAdvance_prefix code s t n entryCount combined

#print axioms checkedAdvance_prefix
#print axioms checkedAdvance_blocks
#print axioms diverges_iff_blocks
#print axioms diverges_of_blocks
#print axioms diverges_of_prefix_blocks

end Solidity.Backend.Passes.Bytes.FullMachine.V2
