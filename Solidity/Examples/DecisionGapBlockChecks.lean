import Solidity.Examples.Decision

/-! Checks array-property block verdicts, coverage, and answer-completeness regressions. -/

namespace Solidity.Examples.Decision

open Solidity.Decide

set_option Elab.async false

/-! Array property blocks past their last key and at two depths, over a
`bool` key, past a member, with a guard that may halt, and a positive `∀`
past the prefix (M7, features 16 to 19, 2026-10-26): each former
counterexample proved, a false variant refuted, the coverage
kernel-checked. -/

-- `gapPartialGuard` is not evaluated here: `gapPartialGuard_verdict` below.
/-- info: ["proved", "proved", "proved", "proved", "proved"] -/
#guard_msgs in
#eval [gapColumn, gapTwoPaths, gapBoolKeyed, gapStructValue, gapPositiveForall].map verdict

/-- info: ["refuted", "refuted", "refuted", "refuted", "refuted", "refuted"] -/
#guard_msgs in
#eval [columnBad, twoPathsBad, boolKeyedBad, structValueBad, partialGuardBad, positiveForallBad].map verdict

theorem gapColumn_covered : gapColumn.Covered = true := by decide +kernel
theorem gapTwoPaths_covered : gapTwoPaths.Covered = true := by decide +kernel
theorem gapBoolKeyed_covered : gapBoolKeyed.Covered = true := by decide +kernel
theorem gapStructValue_covered : gapStructValue.Covered = true := by decide +kernel
theorem gapPartialGuard_covered : gapPartialGuard.Covered = true := by decide +kernel
theorem gapPositiveForall_covered : gapPositiveForall.Covered = true := by decide +kernel
theorem columnBad_covered : columnBad.Covered = true := by decide +kernel

theorem gapColumn_answers : decideGoal gapColumn ≠ .unknown := decideGoal_complete gapColumn_covered rfl

/-- Past `x > 3` the guard `1 < x - 1` returns true, so the block gives entry `1`. -/
theorem gapPartialGuard_valid : Fml.Valid gapPartialGuard := by
  intro σ x h hx
  change (some (decide (3 < x.1)) : Option Bool) = some true at hx
  have hx : 3 < x.1 := by simpa only [Option.some.injEq, decide_eq_true_eq] using hx
  refine h (uintOfNat 1) ?_
  change (PrimTy.uint.ofInt? (x.1 - 1)).bind (fun y => some (decide ((1 : Int) < y.1))) = some true
  have hr : PrimTy.uint.inRange (x.1 - 1) = true := by
    have := x.2
    simp only [PrimTy.inRange, decide_eq_true_eq] at this ⊢
    omega
  rw [PrimTy.ofInt?, dif_pos hr, Option.bind_some, decide_eq_true (by omega : (1 : Int) < x.1 - 1)]

/-- The verdict, from validity by `decideLeaf_proved_iff`: the interpreter
took 56 s to compute it (2026-12-23; finding F4 of `docs/audits/build-speed.md`). -/
theorem gapPartialGuard_verdict : verdict gapPartialGuard = "proved" := by
  have h : decideGoal gapPartialGuard = .proved :=
    (if_neg Bool.false_ne_true).trans
      ((decideLeaf_proved_iff gapPartialGuard_covered).mpr gapPartialGuard_valid)
  rw [verdict, h]

end Solidity.Examples.Decision
