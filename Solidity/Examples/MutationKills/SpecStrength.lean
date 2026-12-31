import Solidity.Goals.SpecStrengthChecked

/-!
# Mutation kills: the spec-strength checker

Laws of `Verdict.isStrong`, `isWeak`, `isVacuous` and `checked`
(`Goals/SpecStrengthChecked.lean`) and a pin of the goal's text.  Each fails under
one-change mutants that `Examples/Goals/SpecStrengthChecked.lean` and
`scripts/spec-strength/spec-strength.test.mjs` accept; the docstrings name them.

Four mutants of `checked` need no kill, being equal to it on all tables:
* swapping the sides of `recorded == reported`, as equality is symmetric;
* looking up the strong, the weak or the vacuous row in `reported` instead of
  `recorded` (three mutants), as the first conjunct already makes the tables equal.

Not covered here: mutants of the tool `scripts/spec-strength/spec-strength.mjs`, which
`spec-strength.test.mjs` tests and no Lean check runs, and the same edit made to both
`recorded` and `reported`: that test's comparison with the generated block rejects it, `checked`
only if a strong, weak (with a survivor) or vacuous row no longer remains.
-/

namespace Solidity.Examples.MutationKills.SpecStrength

open Solidity.Goals.SpecStrength

/-- Only the verdict `strong` counts as strong.  Mutants: `isStrong` also accepts
`vacuous`, every `weak`, `weak []`, or everything. -/
theorem isStrong_iff (v : Verdict) : v.isStrong = true ↔ v = .strong := by
  cases v <;> simp [Verdict.isStrong]

/-- A verdict counts as weak iff it names a survivor; one is enough.
Mutant: `isWeak` asks for two survivors. -/
theorem isWeak_iff (v : Verdict) : v.isWeak = true ↔ ∃ s ss, v = .weak (s :: ss) := by
  rcases v with _ | (_ | _) | _ <;> simp [Verdict.isWeak]

/-- Only the verdict `vacuous` counts as vacuous.  Mutants: `isVacuous` also accepts
`strong`, every `weak`, `weak []`, or everything. -/
theorem isVacuous_iff (v : Verdict) : v.isVacuous = true ↔ v = .vacuous := by
  cases v <;> simp [Verdict.isVacuous]

/-- The check accepts exactly equal tables holding a strong row, a weak row with a
survivor and a vacuous row.  Mutants: the comparison is dropped or one-sided (either
table contained in, a prefix or a suffix of the other, or only the common rows compared),
ignores row order, or compares only lengths or rows without their fixture, function,
verdict or survivors; the strong or the vacuous row is not required; the strong row must
come first. -/
theorem checked_iff (xs ys : List Row) :
    checked xs ys = true ↔
      xs = ys ∧ (∃ r ∈ xs, r.verdict = .strong) ∧
        (∃ r ∈ xs, ∃ s ss, r.verdict = .weak (s :: ss)) ∧ ∃ r ∈ xs, r.verdict = .vacuous := by
  simp only [checked, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, isStrong_iff, isWeak_iff,
    isVacuous_iff, and_assoc]

end Solidity.Examples.MutationKills.SpecStrength

-- The goal checks `recorded` against `reported`.  Its mutants (a table checked against
-- itself, the arguments swapped, the equality alone, `True`) are provable too, so no theorem
-- refutes them; the printed text tells them apart.
/--
info: def Solidity.Goals.specStrengthChecked : Prop :=
Solidity.Goals.SpecStrength.checked Solidity.Goals.SpecStrength.recorded Solidity.Goals.SpecStrength.reported = true
-/
#guard_msgs in #print Solidity.Goals.specStrengthChecked

/-- info: 'Solidity.Examples.MutationKills.SpecStrength.isStrong_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.SpecStrength.isStrong_iff
/-- info: 'Solidity.Examples.MutationKills.SpecStrength.isWeak_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.SpecStrength.isWeak_iff
/-- info: 'Solidity.Examples.MutationKills.SpecStrength.isVacuous_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.SpecStrength.isVacuous_iff
/-- info: 'Solidity.Examples.MutationKills.SpecStrength.checked_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.SpecStrength.checked_iff
