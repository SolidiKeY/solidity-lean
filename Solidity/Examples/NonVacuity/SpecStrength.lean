import Solidity.Goals.SpecStrengthChecked

/-! Non-vacuity of `Solidity.Goals.specStrengthChecked`.

The committed `recorded` and `reported` tables are non-empty and each contains a strong,
a weak (with a named survivor) and a vacuous row. `checked` rejects a one-row change of
verdict or a one-row deletion made to either committed table alone, and the committed
table, against itself, without its rows of one verdict kind. Nothing here reruns the tool. -/

namespace Solidity.Examples.NonVacuity.SpecStrength

open Solidity.Goals.SpecStrength

/-! ## The tables have content -/

theorem recorded_ne_nil : recorded ≠ [] := by simp [recorded]

theorem reported_ne_nil : reported ≠ [] := by simp [reported]

/-- `rows` has a strong row, a weak row naming a survivor, and a vacuous row. -/
def HasAllVerdicts (rows : List Row) : Prop :=
  (∃ r ∈ rows, r.verdict = .strong) ∧
  (∃ r ∈ rows, ∃ s ss, r.verdict = .weak (s :: ss)) ∧
  (∃ r ∈ rows, r.verdict = .vacuous)

theorem recorded_hasAllVerdicts : HasAllVerdicts recorded := by
  simp [HasAllVerdicts, recorded]

theorem reported_hasAllVerdicts : HasAllVerdicts reported := by
  simp [HasAllVerdicts, reported]

/-! ## `checked` rejects disagreeing tables -/

theorem checked_eq_false_of_ne {xs ys : List Row} (h : xs ≠ ys) : checked xs ys = false := by
  simp [checked, h]

/-- The table with the verdict of row `i` replaced by `v`. -/
def changeVerdict (rows : List Row) (i : Nat) (v : Verdict) : List Row :=
  rows.modify i ({ · with verdict := v })

theorem changeVerdict_ne {rows : List Row} {i : Nat} {v : Verdict} (hi : i < rows.length)
    (hv : rows[i].verdict ≠ v) : rows ≠ changeVerdict rows i v := by
  intro h
  have := congrArg (·[i]?) h
  simp only [changeVerdict, List.getElem?_modify, List.getElem?_eq_getElem hi] at this
  exact hv (by simpa using congrArg (Option.map Row.verdict) this)

theorem eraseIdx_ne {rows : List Row} {i : Nat} (hi : i < rows.length) :
    rows ≠ rows.eraseIdx i := by
  intro h
  have := List.eraseIdx_eq_self.mp h.symm
  omega

/-- Changing the verdict of any reported row is caught. -/
theorem checked_changedReport {i : Nat} {v : Verdict} (hi : i < reported.length)
    (hv : reported[i].verdict ≠ v) : checked recorded (changeVerdict reported i v) = false :=
  checked_eq_false_of_ne (changeVerdict_ne (rows := reported) hi hv)

/-- Changing the verdict of any recorded row is caught. -/
theorem checked_changedRecord {i : Nat} {v : Verdict} (hi : i < recorded.length)
    (hv : recorded[i].verdict ≠ v) : checked (changeVerdict recorded i v) reported = false :=
  checked_eq_false_of_ne (changeVerdict_ne (rows := recorded) hi hv).symm

/-- A row missing from the report is caught. -/
theorem checked_missingReport {i : Nat} (hi : i < reported.length) :
    checked recorded (reported.eraseIdx i) = false :=
  checked_eq_false_of_ne (eraseIdx_ne (rows := reported) hi)

/-- A row missing from the record is caught. -/
theorem checked_missingRecord {i : Nat} (hi : i < recorded.length) :
    checked (recorded.eraseIdx i) reported = false :=
  checked_eq_false_of_ne (eraseIdx_ne (rows := recorded) hi).symm

/-! ## Concrete rejected tables -/

/-- `Accounts.bump` reported vacuous instead of strong. -/
theorem checked_bumpVacuous : checked recorded (changeVerdict reported 0 .vacuous) = false :=
  checked_changedReport (by decide) (by decide)

/-- `Ledger.withdraw` reported strong instead of weak: its survivors are lost. -/
theorem checked_withdrawStrong : checked recorded (changeVerdict reported 4 .strong) = false :=
  checked_changedReport (by decide) (by decide)

/-- `Accounts.bump` missing from the report. -/
theorem checked_bumpMissing : checked recorded reported.tail = false :=
  checked_missingReport (i := 0) (by decide)

/-! ## `checked` rejects agreeing tables without one of the verdict kinds -/

theorem checked_noStrong :
    let rows := recorded.filter (!·.verdict.isStrong)
    rows ≠ [] ∧ checked rows rows = false := by decide

theorem checked_noWeak :
    let rows := recorded.filter (!·.verdict.isWeak)
    rows ≠ [] ∧ checked rows rows = false := by decide

theorem checked_noVacuous :
    let rows := recorded.filter (!·.verdict.isVacuous)
    rows ≠ [] ∧ checked rows rows = false := by decide

/-- Non-vacuity of `specStrengthChecked`: both tables are non-empty and hold all three
verdicts, and `checked` is false on a changed verdict and on a missing row. -/
theorem specStrengthChecked_nonvacuous :
    (recorded ≠ [] ∧ reported ≠ []) ∧
    (HasAllVerdicts recorded ∧ HasAllVerdicts reported) ∧
    checked recorded (changeVerdict reported 0 .vacuous) = false ∧
    checked recorded reported.tail = false :=
  ⟨⟨recorded_ne_nil, reported_ne_nil⟩, ⟨recorded_hasAllVerdicts, reported_hasAllVerdicts⟩,
    checked_bumpVacuous, checked_bumpMissing⟩

/--
info: 'Solidity.Examples.NonVacuity.SpecStrength.specStrengthChecked_nonvacuous'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms specStrengthChecked_nonvacuous

/--
info: 'Solidity.Examples.NonVacuity.SpecStrength.checked_changedReport'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms checked_changedReport

/--
info: 'Solidity.Examples.NonVacuity.SpecStrength.checked_changedRecord'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms checked_changedRecord

/--
info: 'Solidity.Examples.NonVacuity.SpecStrength.checked_missingReport'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms checked_missingReport

/--
info: 'Solidity.Examples.NonVacuity.SpecStrength.checked_missingRecord'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms checked_missingRecord

/--
info: 'Solidity.Examples.NonVacuity.SpecStrength.checked_withdrawStrong'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms checked_withdrawStrong

/--
info: 'Solidity.Examples.NonVacuity.SpecStrength.checked_noStrong'
  does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in #print axioms checked_noStrong

/--
info: 'Solidity.Examples.NonVacuity.SpecStrength.checked_noWeak'
  does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in #print axioms checked_noWeak

/--
info: 'Solidity.Examples.NonVacuity.SpecStrength.checked_noVacuous'
  does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in #print axioms checked_noVacuous

end Solidity.Examples.NonVacuity.SpecStrength
