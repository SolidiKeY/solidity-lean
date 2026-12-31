import Solidity.Goals.CounterexamplesReplayed

/-!
# `counterexamplesReplayed` has content

The recorded table is non-empty, every fixture has a row, and `Row.replayed` is
false on concrete rows: a replay recorded as violating the specification but
disagreeing with the certificate (a wrong state or halt), a replay recorded as
not violating the specification (no bug observed), and the table's own row for
`Counter.reset`, recorded as proved and without a replay.

`Row.replayed` reads the flags `scripts/verify-foundry.mjs` recorded. These
theorems are about that reading: they do not show that an EVM run ends in a
given state, or that a program has no bug.
-/

namespace Solidity.Examples.NonVacuity.CounterexamplesReplayed

open Solidity.Goals.CounterexampleReplay

/-- The recorded table has rows. -/
theorem table_nonempty : table ≠ [] := by decide

/-- Every name in `fixtures` has a row; `fixtures` itself is non-empty. -/
theorem fixtures_have_rows :
    fixtures ≠ [] ∧ ∀ f ∈ fixtures, ∃ r ∈ table, r.source = f := by decide

/-- The table's refuted row for `Counter.increment`. -/
def increment : Row :=
  ⟨"Buggy.sol", "Counter", "increment", .refuted, true, some ⟨true, true, "Counter.increment.t.sol"⟩⟩

/-- `increment` with a replay recorded as disagreeing with the certificate, as for a wrong
state or halt. -/
def wrongState : Row := { increment with replay := some ⟨false, true, "Counter.increment.t.sol"⟩ }

/-- `increment` with a replay recorded as not violating the specification, which the script
also records as a disagreement. -/
def noViolation : Row := { increment with replay := some ⟨false, false, "Counter.increment.t.sol"⟩ }

/-- The table's row for `Counter.reset`: verdict `proved`, no recorded replay. -/
def reset : Row := ⟨"Buggy.sol", "Counter", "reset", .proved, false, none⟩

/-- `Row.replayed` holds of a recorded row, so the rejections below are not constant. -/
theorem increment_replayed : increment ∈ table ∧ increment.replayed = true := by decide

/-- A replay recorded as disagreeing is rejected. -/
theorem wrongState_not_replayed : wrongState.replayed = false := by decide

/-- A replay recorded as not violating the specification is rejected, also if it were recorded
as agreeing. -/
theorem noViolation_not_replayed : noViolation.replayed = false ∧
    ({ increment with replay := some ⟨true, false, "Counter.increment.t.sol"⟩ } : Row).replayed = false := by
  decide

/-- The table's `Counter.reset` row, which records no replay, is not `replayed`. -/
theorem reset_not_replayed : reset ∈ table ∧ reset.replayed = false := by decide

/-- The goal's last clause fails for every table that contains one of the two bad rows. -/
theorem bad_row_refutes (t : List Row) (h : wrongState ∈ t ∨ noViolation ∈ t) :
    ¬ ∀ r ∈ t, r.verdict = .refuted → r.certified = true ∧ r.replayed = true := fun all =>
  h.elim (fun h => absurd (all _ h rfl).2 (by decide)) fun h => absurd (all _ h rfl).2 (by decide)

/-- info: 'Solidity.Examples.NonVacuity.CounterexamplesReplayed.table_nonempty' does not depend on any axioms -/
#guard_msgs in #print axioms table_nonempty

/-- info: 'Solidity.Examples.NonVacuity.CounterexamplesReplayed.fixtures_have_rows' does not depend on any axioms -/
#guard_msgs in #print axioms fixtures_have_rows

/-- info: 'Solidity.Examples.NonVacuity.CounterexamplesReplayed.increment_replayed' depends on axioms: [propext] -/
#guard_msgs in #print axioms increment_replayed

/-- info: 'Solidity.Examples.NonVacuity.CounterexamplesReplayed.wrongState_not_replayed' does not depend on any axioms -/
#guard_msgs in #print axioms wrongState_not_replayed

/-- info: 'Solidity.Examples.NonVacuity.CounterexamplesReplayed.noViolation_not_replayed' does not depend on any axioms -/
#guard_msgs in #print axioms noViolation_not_replayed

/-- info: 'Solidity.Examples.NonVacuity.CounterexamplesReplayed.reset_not_replayed' depends on axioms: [propext] -/
#guard_msgs in #print axioms reset_not_replayed

/-- info: 'Solidity.Examples.NonVacuity.CounterexamplesReplayed.bad_row_refutes' does not depend on any axioms -/
#guard_msgs in #print axioms bad_row_refutes

end Solidity.Examples.NonVacuity.CounterexamplesReplayed
